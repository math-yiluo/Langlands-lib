import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint
import Langlands.Representation.Tensor.ProductFunctionals
import Langlands.Representation.Tensor.UnitaryProof

/-!
# Tensor products of invariant forms on functions on the block Levi

The algebraic tensor product `⊗_i (π_i)_K` of the `(𝔤, K)`-modules of blocks is realized on
functions on the block Levi by `v_1 ⊗ ⋯ ⊗ v_m ↦ (m ↦ ∏_i v_i(m_i))`. This realization is
injective, with image `kFiniteLeviProduct π`. Invariant positive forms `h_i` on the blocks
therefore give a sesquilinear form on functions on the block Levi with
`H(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`, positive definite on `kFiniteLeviProduct π`. See the
paired Markdown.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- Evaluation at `g` on the `K`-finite vectors of a block. -/
def blockEval {n : ℕ} (b : Block F n) (g : Langlands.GeneralLinear n F) :
    Module.Dual ℂ b.KFinite :=
  (LinearMap.proj g).comp b.KFinite.subtype

/-- The realization of `⊗_i (π_i)_K` on functions on the block Levi:
`v_1 ⊗ ⋯ ⊗ v_m ↦ (m ↦ ∏_i v_i(m_i))`. -/
def leviTensorMap (π : Blocks F B) : (⨂[ℂ] i, (π i).KFinite) →ₗ[ℂ] (B.Levi F → ℂ) :=
  LinearMap.pi fun m => Langlands.FiniteTensor.productFunctional fun i => blockEval (π i) (m i)

theorem leviTensorMap_tprod (π : Blocks F B) (v : ∀ i, (π i).KFinite) :
    leviTensorMap π (PiTensorProduct.tprod ℂ v) = kFiniteProduct π v := by
  funext m
  simp [leviTensorMap, Langlands.FiniteTensor.productFunctional_tprod, blockEval,
    kFiniteProduct]

theorem leviTensorMap_injective (π : Blocks F B) : Function.Injective (leviTensorMap π) := by
  intro x y hxy
  have hz : x + (-1 : ℂ) • y = 0 := by
    refine Langlands.FiniteTensor.productFunctional_separates
      (fun i (g : Langlands.GeneralLinear (B.size i) F) => blockEval (π i) g) ?_ _ ?_
    · intro i v hv
      apply Subtype.ext
      funext g
      exact hv g
    · intro m
      have h1 := congrFun (congrArg (fun φ => φ + (-1 : ℂ) • leviTensorMap π y) hxy) m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul,
        add_neg_cancel] at h1
      have h2 : leviTensorMap π (x + (-1 : ℂ) • y) m = 0 := by
        rw [map_add, map_smul]
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] using h1
      exact h2
  calc x = x + (-1 : ℂ) • y + y := by
        rw [add_assoc, ← one_smul ℂ y, smul_smul, ← add_smul]
        norm_num
    _ = y := by rw [hz, zero_add]

theorem range_leviTensorMap (π : Blocks F B) :
    LinearMap.range (leviTensorMap π) = kFiniteLeviProduct π := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, leviTensorMap_tprod]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · rw [kFiniteLeviProduct, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨_, leviTensorMap_tprod π v⟩

/-- The sesquilinear form `(x, y) ↦ c(L x, L y)` pulled back from an inner product core `c`
along a linear map `L`. -/
def coreForm {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : InnerProductSpace.Core ℂ V) (L : W →ₗ[ℂ] V) : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => c.inner (L x) (L y))
    (fun x x' y => by rw [map_add, c.add_left])
    (fun r x y => by rw [map_smul, c.smul_left, smul_eq_mul])
    (fun x y y' => by
      rw [map_add, ← c.conj_inner_symm (L x) (L y + L y'), c.add_left, map_add,
        c.conj_inner_symm (L x) (L y), c.conj_inner_symm (L x) (L y')])
    (fun r x y => by
      rw [map_smul, ← c.conj_inner_symm (L x) (r • L y), c.smul_left, map_mul,
        c.conj_inner_symm (L x) (L y), Complex.conj_conj, RingHom.id_apply, smul_eq_mul])

theorem coreForm_apply {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (c : InnerProductSpace.Core ℂ V) (L : W →ₗ[ℂ] V) (x y : W) :
    coreForm c L x y = c.inner (L x) (L y) :=
  rfl

/-- Invariant positive forms `h_i` on the blocks give a Hermitian sesquilinear form `H` on
functions on the block Levi with `H(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`, positive semidefinite,
and positive definite on `kFiniteLeviProduct π`. -/
theorem exists_leviForm (π : Blocks F B) (h : ∀ i, InvariantPositiveForm (π i).gkRep) :
    ∃ H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ,
      (∀ v w : ∀ i, (π i).KFinite,
        H (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i)) ∧
      (∀ φ ψ, conj (H ψ φ) = H φ ψ) ∧ (∀ φ, 0 ≤ (H φ φ).re) ∧
      (∀ φ ∈ kFiniteLeviProduct π, H φ φ = 0 → φ = 0) := by
  obtain ⟨bT, hbT⟩ := Langlands.FiniteTensor.invariantPositiveForm (Fin B.length)
    (fun i => Matrix.unitaryGroup (Fin (B.size i)) F) (fun i => (π i).KFinite)
    (fun i => (π i).gkRep) h
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (V := ⨂[ℂ] i, (π i).KFinite) (leviTensorMap π)
    ((LinearMap.ker_eq_bot (M := ⨂[ℂ] i, (π i).KFinite) (f := leviTensorMap π)).mpr
      (leviTensorMap_injective π))
  have hLΦ : ∀ z, L (leviTensorMap π z) = z := fun z => congrArg (fun T => T z) hL
  refine ⟨coreForm bT.toInnerProductCore L, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [coreForm_apply, ← leviTensorMap_tprod, ← leviTensorMap_tprod, hLΦ, hLΦ]
    exact hbT v w
  · intro φ ψ
    rw [coreForm_apply, coreForm_apply]
    exact bT.conj_inner_symm (L φ) (L ψ)
  · intro φ
    rw [coreForm_apply]
    exact bT.re_inner_nonneg (L φ)
  · intro φ hφ h0
    rw [← range_leviTensorMap] at hφ
    obtain ⟨z, rfl⟩ := hφ
    rw [coreForm_apply, hLΦ] at h0
    rw [bT.definite z h0, map_zero]

end Langlands.NormalizedIntertwining.Archimedean
