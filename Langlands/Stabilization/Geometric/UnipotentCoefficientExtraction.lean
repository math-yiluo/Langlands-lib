import Langlands.Stabilization.Geometric.EmptyUnramifiedProduct
import Langlands.Stabilization.Geometric.UnipotentLocalization
import Langlands.Stabilization.Geometric.UnipotentTranslates

/-! # Unipotent coefficient extraction at equal sets of places -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus.UnramifiedProduct

/-- The two translated families are independent on their respective test spaces.
After specialization to the empty unramified factor, (9.3) and (9.4) separately
imply the two unipotent coefficient assertions. -/
def UnipotentCoefficientExtractionStatement
    (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (_hζ : Q.TrivialOnTorusKernel Z S ζ) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (_hcompact : T.CompactModTorus) (_hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩) : Prop :=
  let τ := Q.classTranslate T hT
  let I := emptyIndexed D
  let u₀ := emptyUnit D
  let E := fun (z : Q.BoundedQuotient Z S) (f : T.space) =>
    I.translateEndoscopicUnipotentForm C Q hT C u₀ z f -
      I.translateUnipotentForm C Q hT u₀ z f
  (∀ α ∈ D.ΓellUnip, I.aUnipS C u₀ α = C.aEll α) ∧
  (∀ α ∈ C.ΓEunip, I.aEndUnipS C u₀ α = C.aEndEll α) ∧
  (∀ f : T.space, (Function.support fun z => E z f).Finite) ∧
  LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥C.ΓEunip =>
    fun f : ↥T.adm => D.invariant x.2.val (τ x.1 f.val)) ∧
  (C.EllipticInputs → (∀ f ∈ T.adm, (∑ᶠ z, E z f) = 0) →
    ∀ α ∈ C.ΓEunip, C.aEndEll α = C.aEll α) ∧
  ∀ h : G.toMultipleGroup.IsQuasiSplit,
    let B := fun (z : Q.BoundedQuotient Z S) (f : T.space) =>
      I.translateStableUnipotentForm C Q hT C h u₀ z f
    (∀ β ∈ C.ΔEunip, I.bUnipS C h u₀ β = C.bEll h β) ∧
    (∀ f : T.space, (Function.support fun z => B z f).Finite) ∧
    (D.StableSpan → D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ →
      ((∀ z, ∀ f ∈ D.stablyNull, τ z f ∈ D.stablyNull) →
        LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥(C.ΔEunip \ C.Δunip) =>
          fun f : ↥(T.adm ⊓ D.stablyNull) => D.endoscopic x.2.val (τ x.1 f.val))) ∧
      ((∀ f ∈ T.adm ⊓ D.stablyNull, (∑ᶠ z, B z f) = 0) →
        ∀ β ∈ C.ΔEunip, β ∉ C.Δunip → C.bEll h β = 0))

end Langlands.Stabilization.Geometric
