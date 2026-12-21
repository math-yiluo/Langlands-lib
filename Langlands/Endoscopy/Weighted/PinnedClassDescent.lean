import Langlands.Endoscopy.Weighted.RefinedPinnedComparison

/-! # Descent to weighted rows on a common pinned orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified.ClassDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard StableOrbit LieOrbitFactor TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u v w e l s z a b i j k

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {Λ : Type z} {D : SurvivingClasses P r J}
  {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent D W)
  {M : DiagramPinned F (SeparableClosure F)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {X : Fixed (SeparableClosure F) M.group}
  (d : LieOrbitFactor (Points (SeparableClosure F) M.group) X
    (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Identify all the refined actions with the pinned action and transport
    the stable orbit and its character. Each face reads the pinned vector
    from the point used by its weighted integral. -/
structure PinnedFamily where
  coords : ∀ y, C.PinnedRefinement y M
  matched : ∀ y, MatchedExpansion D y (C.A y) (C.levi y)
  transport : ∀ y, LieOrbitFactor.Transport (matched y).E.orbit d
  pull : ∀ y, (transport y).PullsCharacter
  extend_eq : ∀ y v, (extend (SeparableClosure F) M.group ((coords y).vector v)).val =
    (transport y).point ((matched y).f v)
  read : ∀ L, (W L).D.L → Space M.group
  read_embed : ∀ y L v, read L (C.embed y L v) = (coords y).vector v
  restriction : C.ω.comp P.M.subtype = P.L.ω
  neutral : P.L.NeutralConjugacy

namespace PinnedFamily

variable {C d} (R : C.PinnedFamily d)

/-- Evaluate the pinned factor at the point of the integral on each face. -/
def rows (L : Λ) : LieDescentRow.{0,a,b,i,j,k} F :=
  { W L with factor := fun c => d.rationalFactor (R.read L ((W L).D.point c)) }

/-- The multiplier on a twist is determined by its matched expansion and
    the two base values. -/
def descent : ClassDescent D R.rows where
  ω := C.ω
  A := C.A
  levi := C.levi
  classes := C.classes
  embed := C.embed
  points := C.points
  κ := fun y => (R.matched y).pinnedScalar C y d

def refinement (y : Fin n) : R.descent.PinnedRefinement y M where
  group := (R.coords y).group
  vector := (R.coords y).vector
  equivariant := (R.coords y).equivariant

theorem comparison [Nonempty Λ] (y : Fin n) :
    (R.refinement y).Comparison d.rationalFactor :=
  (R.matched y).pinned_comparison C y d (R.coords y) (R.transport y) (R.pull y)
    (R.extend_eq y) R.restriction R.neutral

theorem expansion : R.descent.FactorExpansion := by
  intro y x t L
  let : Nonempty Λ := ⟨L⟩
  change C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
    (R.descent.κ y : ℂ) * d.rationalFactor (R.read L ((W L).D.point (C.classes y L ⟨x,t⟩)))
  rw [C.points, R.read_embed]
  exact R.comparison y x t

theorem scalar_eq_relative (y : Fin n)
    (hδ : P.L.q r.val ∈ (P.L.U.target.extension (R.matched y).o').coset)
    (hη : P.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
      (P.L.U.source.extension (R.matched y).o).coset)
    (hb : d.base = (R.matched y).E.orbit.base) :
    (R.descent.κ y : ℂ) = (R.matched y).E.relative := by
  change ((R.matched y).pinnedScalar C y d : ℂ) = _
  rw [MatchedExpansion.pinnedScalar, hb, mul_div_cancel_right]
  exact (R.matched y).E.multiplier_of_mem _ _ _ _ (R.matched y).characters.restriction hδ hη

variable {R₀ : MatchedRoots F} (E₀ : MatchedPinning R₀)

/-- Only the reference pinning must pass the Frobenius test. -/
theorem scalar_one (hF : E₀.FrobeniusTest) (y : Fin n)
    (hδ : P.L.q r.val ∈ (P.L.U.target.extension (R.matched y).o').coset)
    (hη : P.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
      (P.L.U.source.extension (R.matched y).o).coset)
    (he : (R.matched y).E.relative = E₀.relative)
    (hb : d.base = (R.matched y).E.orbit.base) : R.descent.κ y = 1 :=
  Units.ext ((R.scalar_eq_relative y hδ hη hb).trans (he.trans (E₀.relative_one hF)))

variable [∀ y, Fintype (J y)] [Fintype Λ] (hq : P.Comparison) (hJ : C.IntegralExpansion)

include hq hJ

theorem scaled_groups : LieDescentRow.Groups R.descent.scaled (P.transferTerm r) :=
  (classDescentStatement R.descent hq hJ R.expansion).1

theorem normalized_groups (hF : E₀.FrobeniusTest)
    (hδ : ∀ y, P.L.q r.val ∈ (P.L.U.target.extension (R.matched y).o').coset)
    (hη : ∀ y, P.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
      (P.L.U.source.extension (R.matched y).o).coset)
    (he : ∀ y, (R.matched y).E.relative = E₀.relative)
    (hb : ∀ y, d.base = (R.matched y).E.orbit.base) :
    LieDescentRow.Groups R.rows (P.transferTerm r) :=
  (classDescentStatement R.descent hq hJ R.expansion).2
    (fun y => R.scalar_one E₀ hF y (hδ y) (hη y) (he y) (hb y))

include R in
/-- A detecting integral action on one refinement suffices for vanishing,
    with no condition on the base value ratios. -/
theorem transferred_eq_zero {N : DiagramPinned F (SeparableClosure F)} {V : LiePinnedCover M N}
    {H₀ : LocalFieldIntegralModel F N.group} {A : Set (Space M.group)} {X₀ : Space M.group}
    (y : Fin n) (hA : (R.coords y).locus = A) (hX : X₀ ∈ A)
    (hT : (R.coords y).Transports V H₀)
    (hr : HasRamifiedLieTransformation.{a,b,i,j,k} V H₀ X₀ A d.rationalFactor) :
    (P.sums r).transferred = 0 := by
  rcases isEmpty_or_nonempty Λ with he | he
  · exact (LieDescentRow.sum_eq R.descent.scaled (R.scaled_groups hq hJ)).trans
      (Finset.sum_of_isEmpty _)
  exact (R.refinement y).transferred_eq_zero hq hJ R.expansion (R.comparison y) hA hX hT hr

end PinnedFamily
end Langlands.Endoscopy.Weighted.Unramified.ClassDescent
