import Langlands.Endoscopy.Weighted.RamifiedRefinement
import Langlands.Endoscopy.Weighted.MatchedExpansion
import Langlands.Endoscopy.Weighted.OrbitTransport

/-! # Refined transfer in pinned coordinates with change of base value -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard StableOrbit LieOrbitFactor TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u v w e l s z a b i j k

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {Λ : Type z} {D : SurvivingClasses P r J}
  {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent D W) (y : Fin n)

namespace ClassDescent

/-- Keep the weighted integrals, their points and their class maps, evaluating
    the factors on the refined indices of one twist. -/
def evaluate (d : (Σ x, (C.A y).orbit x) → ℂ) (κ : ℂˣ) :
    ClassDescent D (fun L => { W L with factor := fun c => d ((C.classes y L).symm c) }) where
  ω := C.ω
  A := C.A
  levi := C.levi
  classes := C.classes
  embed := C.embed
  points := C.points
  κ := fun _ => κ

end ClassDescent

variable [CharZero F] (B : MatchedExpansion D y (C.A y) (C.levi y))

namespace MatchedExpansion

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- The group comparison does not depend on the factors already assigned
    to the weighted integrals. -/
theorem at_refinement [Nonempty Λ] (hω : C.ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) = (B.scalar : ℂ) *
      B.E.orbit.factor (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X ⟨x,t⟩)) := by
  let d := fun c => B.E.orbit.factor (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X c))
  let C' := C.evaluate y d B.scalar
  have hrow (L : Λ) (c : Σ x, (C.A y).orbit x) : d ((C.classes y L).symm (C.classes y L c)) = d c :=
    congrArg d ((C.classes y L).symm_apply_apply c)
  let L := Classical.arbitrary Λ
  exact (MatchedExpansion.factors C' y B hω hn hrow rfl x t L).trans
    (congrArg ((B.scalar : ℂ) * ·) (hrow L ⟨x,t⟩))

variable {M : DiagramPinned F (SeparableClosure F)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {X : Fixed (SeparableClosure F) M.group}
  (d : LieOrbitFactor (Points (SeparableClosure F) M.group) X
    (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))

/-- The base value ratio is constant across all refinements and all faces. -/
def pinnedScalar : ℂˣ := B.scalar * B.E.orbit.base / d.base

theorem pinnedScalar_one (h : B.Normalized) (hb : d.base = B.E.orbit.base) :
    B.pinnedScalar C y d = 1 := by
  rw [pinnedScalar, B.scalar_one h, hb, mul_div_cancel_right]

private theorem change_base (a b c : ℂˣ) (x y : ℂ) (h : y * (b : ℂ) = x * (c : ℂ)) :
    (a : ℂ) * x = ((a * b / c : ℂˣ) : ℂ) * y := by
  apply mul_right_cancel₀ (Units.ne_zero c)
  rw [mul_assoc, ← h, mul_right_comm _ y, ← Units.val_mul, div_mul_cancel, Units.val_mul]
  ring

variable (A : C.PinnedRefinement y M) (τ : LieOrbitFactor.Transport B.E.orbit d)
  (hχ : τ.PullsCharacter)
  (hv : ∀ v, (extend (SeparableClosure F) M.group (A.vector v)).val = τ.point (B.f v))

include hχ hv in
/-- The factor on the common pinned orbit is evaluated at the refined Lie
    point, with the same transporter as in the weight on the group side. -/
theorem pinned_comparison [Nonempty Λ] (hω : C.ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      (B.pinnedScalar C y d : ℂ) * d.rationalFactor (A.point ⟨x,t⟩) := by
  obtain ⟨g, hg⟩ := B.transporter ⟨x,t⟩
  rw [B.at_refinement C y hω hn, rationalFactor, ClassDescent.PinnedRefinement.point, hv, hg]
  exact change_base B.scalar B.E.orbit.base d.base _ _ (τ.factor_mul hχ g)

include hχ hv in
theorem comparison [Nonempty Λ] (hω : C.ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (hκ : C.κ y = B.pinnedScalar C y d) :
    A.Comparison d.rationalFactor := by
  intro x t
  rw [hκ]
  exact B.pinned_comparison C y d A τ hχ hv hω hn x t

include hχ hv in
/-- Hyperspecial comparison in the pinned coordinates when both factors
    have the same base value. -/
theorem normalized_pinned [Nonempty Λ] (hω : C.ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (hδ : P.L.q r.val ∈ (P.L.U.target.extension B.o').coset)
    (hη : P.L.P.left B.e₀ B.η₀ ∈ (P.L.U.source.extension B.o).coset)
    (hF : B.E.FrobeniusTest) (hb : d.base = B.E.orbit.base) :
    B.pinnedScalar C y d = 1 ∧
    ∀ x t, C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      d.rationalFactor (A.point ⟨x,t⟩) := by
  have he := B.pinnedScalar_one C y d ⟨hδ, hη, B.E.relative_one hF⟩ hb
  refine ⟨he, fun x t => ?_⟩
  rw [B.pinned_comparison C y d A τ hχ hv hω hn x t, he, Units.val_one, one_mul]

end MatchedExpansion
end Langlands.Endoscopy.Weighted.Unramified
