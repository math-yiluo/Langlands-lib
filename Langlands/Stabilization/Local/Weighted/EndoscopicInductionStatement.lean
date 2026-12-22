import Langlands.Stabilization.Local.Weighted.WeightedQuotient
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Induction of the descended endoscopic integral -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z t

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.15(1) from individual endoscopic descent, compatibility of
induction with transfer and the kernel inclusions for the integrals. -/
def EndoscopicInductionLaws : Prop :=
  ∀ (R M G : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W]
    (ι : Type x) [Fintype ι] (κ : Type y) [Fintype κ] (Λ : Type z) [Fintype Λ]
    (L : Λ → Tests.{u,v}) (E : ι → WeightedTransfer R W) (D : κ → WeightedTransfer M W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (V : ∀ j, Submodule ℂ (Dist (D j).target))
    (A : Type t) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (aG aR aM : Submodule ℝ A) (aL : Λ → Submodule ℝ A)
    (c : M.Q →ₗ[ℂ] R.Q) (f : ∀ l, G.Q →ₗ[ℂ] (L l).Q)
    (j : ι → κ) (c' : ∀ i, (D (j i)).target.Q →ₗ[ℂ] (E i).target.Q)
    (I : ∀ k, Dist (D k).target →ₗ[ℂ] Dist G)
    (J : ∀ l i, Dist (E i).target →ₗ[ℂ] Dist (L l)),
    let d := fun l => (descentD aG aR aM (aL l) : ℂ)
    LinearMap.ker (leviTransferSum D V) ≤ LinearMap.ker (weightedFamilySum D V I) →
    (∀ l, LinearMap.ker (leviTransferSum E U) ≤ LinearMap.ker (weightedFamilySum E U (J l))) →
    (∀ i, ∀ δ ∈ U i, (c' i).dualMap δ ∈ V (j i)) →
    (∀ i b, (E i).transfer (c b) = c' i ((D (j i)).transfer b)) →
    (∀ i, ∀ δ ∈ U i, I (j i) ((c' i).dualMap δ) =
      ∑ l, d l • (f l).dualMap (J l i δ)) →
    ∀ γ ∈ LinearMap.range (leviTransferSum E U),
      c.dualMap γ ∈ LinearMap.range (leviTransferSum D V) ∧
      endoscopicIntegral D V I (c.dualMap γ) =
        ∑ l, d l • (f l).dualMap (endoscopicIntegral E U (J l) γ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EndoscopicInductionLaws
