import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Automorphisms of the source datum in weighted transfer -/

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.13. The automorphisms act on the allowed distribution subspace `U`.
For each parameter, equivalence of the dual data is accompanied by the
transport of the transferred tests and the smaller stable integral. -/
def WeightedActionLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W]
    (ι : Type x) [Fintype ι] (E : ι → WeightedTransfer B W) (m : ℕ)
    (S : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target)
    (U : Submodule ℂ (Dist A)) (H : Type y) [Group H] (ρ : H →* (U ≃ₗ[ℂ] U)),
    let datum := fun i => (⟨(E i).dual, (E i).cocycle, (E i).datum⟩ :
      Σ L : TwistedMatrixLGroup W, Σ a : W → ComplexGL L.n, EndoscopicDatum L a)
    (∀ x, ∃ σ : Equiv.Perm ι, ∀ i,
      (∃ D' : EndoscopicDatum (E i).dual (E i).cocycle,
        datum (σ i) = ⟨(E i).dual, (E i).cocycle, D'⟩ ∧ (E i).datum.Equivalent D') ∧
      ∃ e : (E i).target.Q ≃ₗ[ℂ] (E (σ i)).target.Q,
        (∀ f, e ((E i).transfer f) = (E (σ i)).transfer f) ∧
        (∀ (δ : U) f, S (σ i) (ρ x δ) (e f) = S i δ f)) →
    let I := (endoscopicWeighted E m S).comp U.subtype
    (∀ (x : H) (δ : U), I (ρ x δ) = I δ) ∧
    (∀ (s : Finset H) (c : H → ℂ), ∑ x ∈ s, c x = 1 → ∀ δ : U,
      I (∑ x ∈ s, c x • ρ x δ) = I δ ∧ ((∑ x ∈ s, c x • ρ x δ) = 0 → I δ = 0)) ∧
    Submodule.span ℂ {v : U | ∃ (x : H) (δ : U), v = ρ x δ - δ} ≤ LinearMap.ker I

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.WeightedActionLaws
