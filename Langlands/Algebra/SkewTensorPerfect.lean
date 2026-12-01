import Langlands.Algebra.ResidueSurjectiveBijective
import Langlands.Algebra.TensorContractionBlocks

/-! # Perfect tensors from a skew transport and a perfect off-diagonal block -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

section Functionals

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)

/-- A linear functional sends multiples of an ideal into the ideal. -/
theorem mem_of_mem_smul_top {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) (χ : M →ₗ[R] R) :
    χ x ∈ I := by
  have h := Submodule.smul_top_le_comap_smul_top I χ hx
  rwa [Submodule.mem_comap, Ideal.smul_eq_mul, Ideal.mul_top] at h

variable [Module.Free R M] [Module.Finite R M]

/-- On a finite free module, a functional is a combination of functionals with
coefficients in an ideal exactly when all of its values lie in the ideal. -/
theorem mem_smul_top_dual_iff (φ : Module.Dual R M) :
    φ ∈ I • (⊤ : Submodule R (Module.Dual R M)) ↔ ∀ x, φ x ∈ I := by
  constructor
  · intro hφ x
    exact mem_of_mem_smul_top I hφ (Module.Dual.eval R M x)
  · intro hφ
    let b := Module.Free.chooseBasis R M
    rw [← b.sum_dual_apply_smul_coord φ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hφ _) trivial

end Functionals

variable {R : Type*} [CommRing R] [IsLocalRing R]
  {M N F G Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup Q] [Module R Q]
  [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- **Perfectness from a skew transport.** Let `t ∈ M ⊗ N` be a tensor of finite
free modules of the same rank over a local ring. Suppose that `F → M → Q` is exact
with surjective quotient map and split inclusion, that `G → N` is a split inclusion,
that the block `β` of `t` with `(π ⊗ 1) t = (1 ⊗ ι_G) β` is perfect, and that a
linear map `L : N → M` makes `(1 ⊗ L) t` skew under interchange and carries `G`
onto `F` modulo the maximal ideal. Then contraction with `t` is bijective. -/
theorem tensorContraction_bijective_of_skew {ιF : F →ₗ[R] M} {πM : M →ₗ[R] Q}
    {ιG : G →ₗ[R] N} (t : M ⊗[R] N) (β : Q ⊗[R] G) (L : N →ₗ[R] M)
    (hrank : Module.finrank R M = Module.finrank R N)
    (hπ : Function.Surjective πM) (hex : LinearMap.ker πM ≤ LinearMap.range ιF)
    (p : M →ₗ[R] F) (hp : p ∘ₗ ιF = LinearMap.id)
    (q : N →ₗ[R] G) (hq : q ∘ₗ ιG = LinearMap.id)
    (h₁ : TensorProduct.map πM LinearMap.id t = TensorProduct.map LinearMap.id ιG β)
    (hβ : Function.Bijective (tensorContraction β))
    (hswap : TensorProduct.comm R M M (TensorProduct.map LinearMap.id L t) =
      -TensorProduct.map LinearMap.id L t)
    (hL : ∀ f : F, ∃ g : G,
      ιF f - L (ιG g) ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    Function.Bijective (tensorContraction t) := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  let t' := TensorProduct.map LinearMap.id L t
  let C := tensorContraction t
  let C' := tensorContraction t'
  have hC' (φ : Module.Dual R M) : C' φ = L (C φ) := by
    change tensorContraction (TensorProduct.map LinearMap.id L t) φ = _
    rw [tensorContraction_map, LinearMap.dualMap_id, LinearMap.id_apply]
  have hskew (φ ψ : Module.Dual R M) : φ (C' ψ) = -ψ (C' φ) := by
    have h := tensorContraction_flip t' ψ φ
    change ψ (tensorContraction (TensorProduct.comm R M M t') φ) = φ (C' ψ) at h
    rw [hswap, map_neg, LinearMap.neg_apply, map_neg] at h
    exact h.symm
  have hrankD : Module.finrank R (Module.Dual R M) = Module.finrank R N :=
    (Module.Free.chooseBasis R M).toDualEquiv.finrank_eq.symm.trans hrank
  apply bijective_of_reduction_injective 𝔪 hrankD C
  intro φ hφ
  have hφ' : ∀ ψ : Module.Dual R M, φ (C' ψ) ∈ 𝔪 := by
    intro ψ
    rw [hskew, hC']
    exact 𝔪.neg_mem (mem_of_mem_smul_top 𝔪 (Submodule.smul_top_le_comap_smul_top 𝔪 L hφ) ψ)
  have hG (g : G) : φ (L (ιG g)) ∈ 𝔪 := by
    obtain ⟨ψ, hψ⟩ := hβ.2 g
    have h := tensorContraction_comp_quotient πM ιG t β h₁ ψ
    have e : C' (ψ ∘ₗ πM) = L (ιG g) := by
      rw [hC']
      change L (tensorContraction t (ψ ∘ₗ πM)) = _
      rw [h, hψ]
    rw [← e]
    exact hφ' _
  have hF (f : F) : φ (ιF f) ∈ 𝔪 := by
    obtain ⟨g, hg⟩ := hL f
    have h := mem_of_mem_smul_top 𝔪 hg φ
    rw [map_sub] at h
    have h' := 𝔪.add_mem h (hG g)
    rwa [sub_add_cancel] at h'
  let φ₂ : Module.Dual R M := (φ ∘ₗ ιF) ∘ₗ p
  have hφ₂ : φ₂ ∈ 𝔪 • (⊤ : Submodule R (Module.Dual R M)) :=
    (mem_smul_top_dual_iff 𝔪 φ₂).mpr fun x => hF (p x)
  let φ₁ := φ - φ₂
  have hφ₁F : φ₁ ∘ₗ ιF = 0 := by
    apply LinearMap.ext
    intro f
    change φ (ιF f) - φ (ιF (p (ιF f))) = 0
    rw [← LinearMap.comp_apply p ιF, hp, LinearMap.id_apply, sub_self]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual R Q, ψ ∘ₗ πM = φ₁ := by
    have hk : LinearMap.ker πM ≤ LinearMap.ker φ₁ := by
      intro x hx
      obtain ⟨y, rfl⟩ := hex hx
      exact LinearMap.congr_fun hφ₁F y
    refine ⟨((LinearMap.ker πM).liftQ φ₁ hk).comp
      (πM.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : (πM.quotKerEquivOfSurjective hπ).symm (πM x) = (LinearMap.ker πM).mkQ x :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    rw [this]
    rfl
  have hCφ₁ : ιG (tensorContraction β ψ) ∈ 𝔪 • (⊤ : Submodule R N) := by
    rw [← tensorContraction_comp_quotient πM ιG t β h₁ ψ, hψ]
    change C (φ - φ₂) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ hφ (Submodule.smul_top_le_comap_smul_top 𝔪 C hφ₂)
  have hβψ : tensorContraction β ψ ∈ 𝔪 • (⊤ : Submodule R G) := by
    have h := Submodule.smul_top_le_comap_smul_top 𝔪 q hCφ₁
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, hq, LinearMap.id_apply] at h
    exact h
  have hψm : ψ ∈ 𝔪 • (⊤ : Submodule R (Module.Dual R Q)) := by
    let e := LinearEquiv.ofBijective _ hβ
    have h := Submodule.smul_top_le_comap_smul_top 𝔪 e.symm.toLinearMap hβψ
    rw [Submodule.mem_comap] at h
    have h' : e.symm.toLinearMap (tensorContraction β ψ) = ψ := e.symm_apply_apply ψ
    rwa [h'] at h
  have hφ₁m : φ₁ ∈ 𝔪 • (⊤ : Submodule R (Module.Dual R M)) := by
    rw [← hψ]
    exact Submodule.smul_top_le_comap_smul_top 𝔪 πM.dualMap hψm
  rw [← sub_add_cancel φ φ₂]
  exact Submodule.add_mem _ hφ₁m hφ₂

omit [IsLocalRing R] [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N] in
/-- If the contraction with `t` is injective and the off-diagonal block `β` is
surjective, a functional contracts into the second submodule exactly when it
vanishes on the first. -/
theorem tensorContraction_mem_range_iff {ιF : F →ₗ[R] M} {πM : M →ₗ[R] Q}
    {ιG : G →ₗ[R] N} (t : M ⊗[R] N) (β : Q ⊗[R] G)
    (hC : Function.Injective (tensorContraction t))
    (hπ : Function.Surjective πM) (hex : LinearMap.ker πM ≤ LinearMap.range ιF)
    (hcomp : πM ∘ₗ ιF = 0)
    (h₁ : TensorProduct.map πM LinearMap.id t = TensorProduct.map LinearMap.id ιG β)
    (hβ : Function.Surjective (tensorContraction β)) (φ : Module.Dual R M) :
    tensorContraction t φ ∈ LinearMap.range ιG ↔ ∀ x ∈ LinearMap.range ιF, φ x = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x ⟨f, rfl⟩
    obtain ⟨ψ, rfl⟩ := hβ g
    have h := tensorContraction_comp_quotient πM ιG t β h₁ ψ
    rw [hg] at h
    have hφ := hC h
    rw [← hφ, LinearMap.comp_apply, ← LinearMap.comp_apply πM ιF, hcomp, LinearMap.zero_apply,
      map_zero]
  · intro hφ
    have hk : LinearMap.ker πM ≤ LinearMap.ker φ := by
      intro x hx
      exact hφ x (hex hx)
    let ψ : Module.Dual R Q := ((LinearMap.ker πM).liftQ φ hk).comp
      (πM.quotKerEquivOfSurjective hπ).symm.toLinearMap
    have hψ : ψ ∘ₗ πM = φ := by
      apply LinearMap.ext
      intro x
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have : (πM.quotKerEquivOfSurjective hπ).symm (πM x) = (LinearMap.ker πM).mkQ x :=
        (LinearEquiv.symm_apply_eq _).mpr rfl
      rw [this]
      rfl
    rw [← hψ, tensorContraction_comp_quotient πM ιG t β h₁ ψ]
    exact ⟨_, rfl⟩

end Langlands.Algebra
