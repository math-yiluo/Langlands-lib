import Langlands.Stabilization.Geometric.OrbitalInnerInvariance
import Langlands.Stabilization.Geometric.UnipotentFlagStability
import Langlands.Stabilization.Geometric.UnipotentInduction

/-! # Regular stable sums detecting stable Levi restriction -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests

/-- The ambient form determined by induction of a strongly regular
stable sum on the Levi. This finite sum uses the chosen basis coordinates
and does not select any representative of the constant term. -/
def LeviInduction.pullRegularSum {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (δ : I.M.ζ.RegularStableClass I.M.V) : A.T.space →ₗ[ℂ] ℂ :=
  ∑ c ∈ δ.orbits, ∑ p ∈ (I.finite (I.M.D.orbital c)).toFinset,
    (I.indΓ (I.M.D.orbital c) p).val

/-- The stable restriction condition of the unipotent flag formula can
be checked by finite-dimensional interpolation of the induced regular
sums on a detecting set. It gives stable support of the induced
endoscopic vectors at the identity part. -/
def LeviStableRestrictionStatement : Prop :=
  UnipotentInductionStatement.{u,v,w,r} → OrbitalRegularityStatement.{u} →
  RegularConjugationStatement.{u} → OrbitalInnerInvarianceStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A) (p : A.ζ.Part A.V), A.ζ.IsUnipotentPart A.V p →
    I.SemisimpleSupport → A.D.RegularNormalization → I.M.D.RegularNormalization →
    ∀ H : ArchCompact A.Z A.V,
    A.T.space = (hecke A.ζ A.V A.T.arch A.T.center_mem H).space →
    let W := Submodule.span ℂ (Set.range A.D.regularStableSum)
    (∀ f g, I.constantTerm f g → ∀ δ, I.pullRegularSum δ f = I.M.D.regularStableSum δ g) ∧
    (I.StableRestriction p ↔ ∀ f ∈ A.D.stablyNull, ∀ g, I.constantTerm f g →
      g ∈ I.M.D.stablyNull) ∧
    (∀ R : Set (I.M.ζ.RegularStableClass I.M.V),
      (∀ g, (∀ δ ∈ R, I.M.D.regularStableSum δ g = 0) → g ∈ I.M.D.stablyNull) →
      (I.StableRestriction p ↔ ∀ δ ∈ R, ∀ E : Submodule ℂ A.T.space, FiniteDimensional ℂ E →
        ∃ l ∈ W, ∀ f ∈ E, l f = I.pullRegularSum δ f)) ∧
    (I.StableRestriction p ↔ ∀ δ, (fun f => I.pullRegularSum δ f) ∈
      closure ((fun l : A.T.space →ₗ[ℂ] ℂ => fun f => l f) '' (W : Set _))) ∧
    (I.StableRestriction p → ∀ ν ∈ I.M.D.Δ,
      (I.indΔ ν p).val ∈ A.D.SDunip ∧
      (A.D.StableSpan → ∀ b, I.resΔ ⟨p,b⟩ ν ≠ 0 → (⟨p,b⟩ : A.D.ΔE) ∈ A.D.Δunip))

end Langlands.Stabilization.Geometric
