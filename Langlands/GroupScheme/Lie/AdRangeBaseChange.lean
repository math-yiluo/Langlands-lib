import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.Algebra.GradedSl2Kernel
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Powers of adjoint maps under extension of the base field

For a field extension `K/k` and a `k`-subspace `W` of `V`, a vector `v` with `1 ⊗ v ∈ K ⊗ W`
lies in `W` (`mem_of_one_tmul_mem_baseChange`); hence `1 ⊗ v ∈ range (f_K)` forces
`v ∈ range f` (`mem_range_of_one_tmul_mem_range_baseChange`). For a Lie algebra `L` over `k`,
`ad (1 ⊗ x) = (ad x)_K` on `K ⊗ L` (`ad_one_tmul`).

For an affine group scheme `G` of finite type over `k` with Lie algebra `𝔤`, `baseChangeVector K X`
is the image of `X ∈ 𝔤` in the Lie algebra of the base change `G_K`, through
`K ⊗ 𝔤 ≅ Lie(G)(K) ≅ Lie(G_K)`. Nilpotency of `ad X` passes up
(`ad_baseChangeVector_pow_eq_zero`), and `X ∈ range (ad X)^2` descends
(`mem_range_ad_pow_of_baseChangeVector`).
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie.AdBaseChange

section Linear

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {V V' : Type v} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A vector whose extension of scalars lies in the extension of scalars of a subspace lies in the
subspace. -/
theorem mem_of_one_tmul_mem_baseChange {W : Submodule k V} {v : V}
    (h : (1 : K) ⊗ₜ[k] v ∈ W.baseChange K) : v ∈ W := by
  have hle : W.baseChange K ≤ LinearMap.ker (W.mkQ.baseChange K) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, tmul_zero]
  have h0 := hle h
  rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, Module.FaithfullyFlat.one_tmul_eq_zero_iff,
    Submodule.mkQ_apply] at h0
  exact (Submodule.Quotient.mk_eq_zero W).mp h0

/-- A vector whose extension of scalars lies in the range of the extension of scalars of a linear
map lies in the range of the map. -/
theorem mem_range_of_one_tmul_mem_range_baseChange (f : V →ₗ[k] V') {v : V'}
    (h : (1 : K) ⊗ₜ[k] v ∈ LinearMap.range (f.baseChange K)) : v ∈ LinearMap.range f := by
  rw [Langlands.Algebra.range_baseChange_eq] at h
  exact mem_of_one_tmul_mem_baseChange K h

end Linear

section LieAlg

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {L : Type v} [LieRing L] [LieAlgebra k L]

/-- The adjoint map of `1 ⊗ x` is the extension of scalars of the adjoint map of `x`. -/
theorem ad_one_tmul (x : L) :
    LieAlgebra.ad K (K ⊗[k] L) ((1 : K) ⊗ₜ[k] x) = (LieAlgebra.ad k L x).baseChange K := by
  refine TensorProduct.AlgebraTensorModule.ext fun a y => ?_
  rw [LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
    LinearMap.baseChange_tmul, LieAlgebra.ad_apply]

theorem ad_one_tmul_pow (x : L) (n : ℕ) :
    LieAlgebra.ad K (K ⊗[k] L) ((1 : K) ⊗ₜ[k] x) ^ n = (LieAlgebra.ad k L x ^ n).baseChange K := by
  rw [ad_one_tmul, LinearMap.baseChange_pow]

/-- Powers of adjoint maps are transported by Lie algebra equivalences. -/
theorem ad_pow_lieEquiv_apply {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂]
    [LieAlgebra K L₂] (e : L₁ ≃ₗ⁅K⁆ L₂) (x y : L₁) (n : ℕ) :
    (LieAlgebra.ad K L₂ (e x) ^ n) (e y) = e ((LieAlgebra.ad K L₁ x ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieEquiv.map_lie]

end LieAlg

section GroupScheme

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "G_K" =>
  Functor.obj (GroupScheme.baseChange (Langlands.GroupScheme.algebraBaseMap k K)) G

local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (Langlands.GroupScheme.algebraBaseMap k K))
  infer_instance

local instance : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType
    (Limits.pullback.snd G.X.hom (Langlands.GroupScheme.algebraBaseMap k K))
  infer_instance

/-- The identification `K ⊗ Lie(G) ≅ Lie(G_K)` of Lie algebras over `K`. -/
def baseChangeLieEquiv : K ⊗[k] Additive (lieKernel G k) ≃ₗ⁅K⁆ Additive (lieKernel G_K K) :=
  (kernelScalarExtensionLieEquiv G K).trans (kernelBaseChangeLieEquiv k K G).symm

/-- The image of `X ∈ Lie(G)` in `Lie(G_K)`. -/
def baseChangeVector (X : Additive (lieKernel G k)) : Additive (lieKernel G_K K) :=
  baseChangeLieEquiv K ((1 : K) ⊗ₜ[k] X)

/-- `baseChangeVector K X` is the image of `X` under the field extension map of tangent kernels. -/
theorem baseChangeVector_eq_kernelFieldExtension (X : Additive (lieKernel G k)) :
    baseChangeVector K X = Additive.ofMul (kernelFieldExtension (K := K) G X.toMul) := by
  apply (kernelBaseChangeLinearEquiv k K G K).injective
  refine (LieEquiv.apply_symm_apply (kernelBaseChangeLieEquiv k K G) _).trans ?_
  change kernelScalarExtension G K ((1 : K) ⊗ₜ[k] X) = _
  rw [kernelScalarExtension_tmul, one_smul, kernelBaseChangeLinearEquiv_ofMul]
  simp only [kernelFieldExtension, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

theorem ad_baseChangeVector_pow_apply (X : Additive (lieKernel G k)) (n : ℕ)
    (y : K ⊗[k] Additive (lieKernel G k)) :
    (LieAlgebra.ad K _ (baseChangeVector K X) ^ n) (baseChangeLieEquiv K y) =
      baseChangeLieEquiv K ((LieAlgebra.ad k _ X ^ n).baseChange K y) := by
  rw [baseChangeVector, ad_pow_lieEquiv_apply, ad_one_tmul_pow]

/-- Nilpotency of `ad X` passes to the base change. -/
theorem ad_baseChangeVector_pow_eq_zero {X : Additive (lieKernel G k)} {n : ℕ}
    (h : LieAlgebra.ad k _ X ^ n = 0) : LieAlgebra.ad K _ (baseChangeVector K X) ^ n = 0 := by
  refine LinearMap.ext fun z => ?_
  rw [← (baseChangeLieEquiv K (G := G)).apply_symm_apply z, ad_baseChangeVector_pow_apply, h, LinearMap.baseChange_zero, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply]

/-- `X ∈ range (ad X)^n` descends from the base change. -/
theorem mem_range_ad_pow_of_baseChangeVector {X : Additive (lieKernel G k)} {n : ℕ}
    (h : baseChangeVector K X ∈ LinearMap.range (LieAlgebra.ad K _ (baseChangeVector K X) ^ n)) :
    X ∈ LinearMap.range (LieAlgebra.ad k _ X ^ n) := by
  obtain ⟨z, hz⟩ := h
  rw [← (baseChangeLieEquiv K (G := G)).apply_symm_apply z, ad_baseChangeVector_pow_apply,
    baseChangeVector] at hz
  exact mem_range_of_one_tmul_mem_range_baseChange K _ ⟨_, (baseChangeLieEquiv K).injective hz⟩

end GroupScheme

end Langlands.GroupScheme.Lie.AdBaseChange
