import Langlands.Ngo.Counting.LieIntegralTest
import Langlands.Ngo.Counting.PicardPoints
import Langlands.Group.TwistedCoset

/-! # Picard and coefficient actions on integral Lie cosets -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Counting
open Endoscopy.StableOrbit TwistedCoset
universe u

attribute [local instance] RelativeVector.affine

set_option maxHeartbeats 1600000 in
/-- An integral conjugation condition on the centralizer makes the Picard quotient
act on the Lie cosets, compatibly with a coefficient automorphism. -/
def LieCosetActionStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [ValuativeRel F] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] (ρ : L ≃ₐ[F] L)
    (hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    {G : GroupScheme (Spec (.of F))} (M : IntegralModel ↥𝒪[F] F G)
    (V : RelativeVector M.group) (W : RelativeVector G),
    let H := G.affinePoints (CommAlgCat.of F L)
    let σ := G.affinePointAut ρ
    let U := (M.baseChangeValued L).integralPoints.map (baseChangeCoeffEquiv F L G).toMonoidHom
    let D := lieIntegralTest M V W L
    letI := galoisOnSections L W.X
    letI := actionOnSections L W.adjointAction
    (∀ z, ρ • z ∈ D ↔ z ∈ D) ∧
    ∀ (x : Over.mk (𝟙 (Spec (.of F))) ⟶ W.X) (J : CommGroupScheme (Spec (.of F)))
      (t : J.toGrp ≅ fibreGroup W.adjointAction x) (N : IntegralModel ↥𝒪[F] F J.toGrp),
      let y := (fixedSection L x).val
      let c := (baseChangeCoeffEquiv F L J.toGrp).trans
        (coefficientStabilizerEquiv L W.adjointAction x t)
      let s := picardAut N L ρ hρ
      (∀ g : H, g⁻¹ • y ∈ D → ∀ j ∈ (N.baseChangeValued L).integralPoints,
        g⁻¹ * (c j).val * g ∈ U) →
      let X := ↥(locus U y D)
      ∃ (a : MulAction (PicardPoints N L) X) (τ : X ≃ X),
        letI := a
        (∀ p m, τ (p • m) = s p • τ m) ∧
        (∀ (m : X) (g : H), m.val = QuotientGroup.mk g → (τ m).val = QuotientGroup.mk (σ g)) ∧
        ∀ j (m : X), (picardClass N L j • m).val = (c j).val • m.val

end Langlands.Ngo.Counting
