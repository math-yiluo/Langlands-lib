import Langlands.Endoscopy.Weighted.MatchedWordReduction
import Langlands.Endoscopy.Weighted.MatchedLieTransport

/-! # Descent on the integral representatives through one reference pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality TwistedConjugacy Multiplicative
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : PinnedLieTarget M X T₀)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace Unramified.ClassDescent

universe u v w e l s z a b i j k

variable {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {Λ : Type z} {S : SurvivingClasses P r J}
  {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent S W)

namespace MatchedFamily
open groupCohomology

variable {D C} (B : C.MatchedFamily D)
  {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I]
  {E₀ : MatchedPinning R₀} {N : Type} [CommGroup N] [MulDistribMulAction E₀.W N]
  {ι₀ : H2 (Rep.ofMulDistribMulAction E₀.W N) →+ Additive ℂˣ}
  (D₀ : E₀.WordData ι₀)

/-- Placement and transport on one surviving twist, relative to fixed
reference words. The two cosets refer to the original extension data. -/
structure WordAlignment (y : Fin n) where
  roots : D.RootTransport (B.matched y).R
  pin : LieSplitting.PinningChange (B.matched y).E.p D.Z.splitting (B.transport y)
  target : P.L.q r.val ∈ (P.L.U.target.extension (B.matched y).o').coset
  source : P.L.P.left (B.matched y).e₀ (B.matched y).η₀ ∈
    (P.L.U.source.extension (B.matched y).o).coset
  [normal : Normal F (B.matched y).R.K]
  [alg : Algebra (B.matched y).R.K (SeparableClosure F)]
  [tower : IsScalarTower F (B.matched y).R.K (SeparableClosure F)]
  [finite : Fintype (B.matched y).R.D.I]
  [coeff : MulDistribMulAction (B.matched y).E.W N]
  invariant : H2 (Rep.ofMulDistribMulAction (B.matched y).E.W N) →+ Additive ℂˣ
  words : (B.matched y).E.WordData invariant
  transport : words.pair.Comparison D₀.pair

namespace WordAlignment
variable {B D₀} {y : Fin n} (H : B.WordAlignment D₀ y)

def normalization : B.Normalization E₀ y where
  roots := H.roots
  pin := H.pin
  target := H.target
  source := H.source
  relative := by
    let := H.normal
    let := H.alg
    let := H.tower
    let := H.finite
    let := H.coeff
    exact H.words.compare D₀ H.transport

include H in
/-- With the two extensions trivial at the base points, the only scalar
is the relative constant of the fixed reference. -/
theorem scalar : (B.family.descent.κ y : ℂ) = E₀.relative :=
  (B.family.scalar_eq_relative y H.target H.source
    (H.roots.base_eq (B.matched y).E (B.transport y) (B.family.pull y) H.pin)).trans
      H.normalization.relative

include H in
theorem pointwise (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) = E₀.relative *
      D.orbit.rationalFactor ((B.coords y).vector
        ((scOrbitTransporter (C.A y).π ((C.A y).X x) t)⁻¹ • (C.A y).pr ((C.A y).X x))) := by
  rw [B.pointwise, H.scalar]
  rfl

include H in
theorem scalar_one (d : E₀.UnramifiedData) : B.family.descent.κ y = 1 :=
  B.scalar_one d.test y H.normalization

include H in
/-- The Lie factor uses the very point in the indicated quotient integral. -/
theorem normalized (d : E₀.UnramifiedData) (x : J y) (t : (C.A y).orbit x) (L : Λ) :
    B.read L ((W L).D.point (C.classes y L ⟨x,t⟩)) = (B.coords y).vector
      ((scOrbitTransporter (C.A y).π ((C.A y).X x) t)⁻¹ • (C.A y).pr ((C.A y).X x)) ∧
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      D.orbit.rationalFactor (B.read L ((W L).D.point (C.classes y L ⟨x,t⟩))) := by
  rw [C.points, B.read_embed]
  exact ⟨rfl, B.normalized d.test y H.normalization x t⟩

variable [∀ y, Fintype (J y)] [Fintype Λ]

include H in
theorem refined_term (d : E₀.UnramifiedData) (hJ : C.IntegralExpansion) (x : J y) :
    (S.index ⟨y,x⟩ : ℂ) * P.transferTerm r (S.label ⟨y,x⟩) =
      ∑ L, ∑ t : (C.A y).orbit x, (B.family.rows L).term (C.classes y L ⟨x,t⟩) := by
  have he := B.family.descent.refined_term hJ B.expansion y x
  rw [H.scalar_one d] at he
  simp only [Units.val_one, one_mul] at he
  exact he

theorem groups (d : E₀.UnramifiedData) (hq : P.Comparison) (hJ : C.IntegralExpansion)
    (h : ∀ y, B.WordAlignment D₀ y) : LieDescentRow.Groups B.family.rows (P.transferTerm r) :=
  B.groups hq hJ d.test (fun y => (h y).normalization)

end WordAlignment
end MatchedFamily
end Unramified.ClassDescent
end Langlands.Endoscopy.Weighted
