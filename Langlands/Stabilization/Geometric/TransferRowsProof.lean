import Langlands.Stabilization.Geometric.TransferRows

/-! # Inversion of the geometric transfer rows -/

open Module

universe u

namespace Langlands.Stabilization.Geometric

namespace TransferRows

variable {ι κ I J M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]

private theorem mapped (A : Basis ι ℂ M) (e : ι ↪ I) (x : M)
    (g : M →ₗ[ℂ] N) (v : I → N) (hv : ∀ i, v (e i) = g (A i)) :
    Finsupp.linearCombination ℂ v (Finsupp.embDomain e (A.repr x)) = g x := by
  have h : v ∘ e = g ∘ A := funext hv
  rw [Finsupp.linearCombination_embDomain, h, ← Finsupp.apply_linearCombination,
    A.linearCombination_repr]

private theorem evaluate {U : Submodule ℂ (H →ₗ[ℂ] ℂ)}
    (A : Basis ι ℂ U) (e : ι ↪ I) (x : U)
    (v : I → H →ₗ[ℂ] ℂ) (hv : ∀ i, v (e i) = (A i).val) (f : H) :
    x.val f = ∑ j ∈ (Finsupp.embDomain e (A.repr x)).support,
      (Finsupp.embDomain e (A.repr x)) j * v j f := by
  have h := congrArg (fun d : H →ₗ[ℂ] ℂ => d f) (mapped A e x U.subtype v hv).symm
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Submodule.subtype_apply] using h

private theorem compose (A : Basis ι ℂ M) (B : Basis κ ℂ M) (e : ι ↪ I) (d : κ ↪ J)
    (v : I → J →₀ ℂ) (hv : ∀ i, v (e i) = Finsupp.embDomain d (B.repr (A i)))
    (k : κ) (j : J) :
    (∑ i ∈ (Finsupp.embDomain e (A.repr (B k))).support,
      (Finsupp.embDomain e (A.repr (B k))) i * v i j) = Finsupp.single (d k) (1 : ℂ) j := by
  let g := (Finsupp.lmapDomain ℂ ℂ d).comp B.repr.toLinearMap
  have hg : ∀ i, v (e i) = g (A i) := by
    intro i
    rw [hv, Finsupp.embDomain_eq_mapDomain]
    rfl
  have h := congrArg (fun c : J →₀ ℂ => c j) (mapped A e (B k) g v hg)
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    B.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using h

end TransferRows

open TransferRows

/-- The supports, expansions and adjoint identities of the transfer and
inverse rows on the full geometric bases, (5.3)–(5.5). -/
theorem transferRows : TransferRowsStatement.{u} := by
  intro F _ _ G Z ζ V T D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ γ h
    rw [DistributionBasis.transfer, Finsupp.support_embDomain, Finset.mem_map] at h
    obtain ⟨i, _, rfl⟩ := h
    rfl
  · intro γ δ h
    rw [DistributionBasis.inverse, Finsupp.support_embDomain, Finset.mem_map] at h
    obtain ⟨i, _, rfl⟩ := h
    rfl
  · intro δ f
    exact evaluate (D.A δ.1) (Function.Embedding.sigmaMk δ.1)
      (D.B δ.1 δ.2) D.invariant (fun _ => rfl) f
  · intro γ f
    exact evaluate (D.B γ.1) (Function.Embedding.sigmaMk γ.1)
      (D.A γ.1 γ.2) D.endoscopic (fun _ => rfl) f
  · intro γ γ'
    exact compose (D.B γ.1) (D.A γ.1) (Function.Embedding.sigmaMk γ.1)
      (Function.Embedding.sigmaMk γ.1) D.transfer (fun _ => rfl) γ.2 γ'
  · intro δ δ'
    exact compose (D.A δ.1) (D.B δ.1) (Function.Embedding.sigmaMk δ.1)
      (Function.Embedding.sigmaMk δ.1) D.inverse (fun _ => rfl) δ.2 δ'

end Langlands.Stabilization.Geometric
