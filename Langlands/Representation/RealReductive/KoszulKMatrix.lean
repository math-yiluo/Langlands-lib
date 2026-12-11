import Langlands.Representation.RealReductive.ExteriorAdjointRepresentation
import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Representation.RealReductive.SmoothKAutomorphismDifferential
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.Archimedean.ExteriorAlgebraMapDerivative
import Langlands.Algebra.DualExteriorTrace

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator
open Langlands.CliffordWigner Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.CliffordWigner

/-- The exterior algebra of a finite-dimensional complex vector space is finite-dimensional
(it has the basis `Module.Basis.ExteriorAlgebra` indexed by the finite subsets of a basis). -/
instance finiteDimensional_exteriorAlgebra {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (ExteriorAlgebra ℂ V) :=
  Module.Finite.of_basis (Module.finBasis ℂ V).ExteriorAlgebra

end Langlands.CliffordWigner

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## The representation of `G` on `Λ 𝔤_ℂ^*` -/

theorem complexAdjoint_symm_apply (g : G) (x : R.complexLieAlgebra) :
    (R.complexAdjoint g).symm x = R.complexAdjoint g⁻¹ x := by
  rw [LieEquiv.symm_apply_eq]
  change x = (R.complexAdjoint g * R.complexAdjoint g⁻¹) x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- `Λ(Ad(g)^{-*}) = Λ(Ad(g⁻¹)^*)`. -/
theorem dualExteriorMap_complexAdjoint (g : G) :
    dualExteriorMap (R.complexAdjoint g).toLinearEquiv =
      transposeMap ((R.complexAdjoint g⁻¹).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _) := by
  have h : (R.complexAdjoint g).toLinearEquiv.symm.toLinearMap =
      (R.complexAdjoint g⁻¹).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun x => R.complexAdjoint_symm_apply g x
  rw [dualExteriorMap, h]

/-- **The representation `g ↦ Λ(Ad(g)^{-*})` of `G` on `Λ 𝔤_ℂ^*`**: `Ad(g)` acts on a linear
form by `φ ↦ φ ∘ Ad(g)⁻¹` and on the exterior algebra of the dual by the induced algebra
automorphism. -/
def dualExteriorAdjoint : Representation ℂ G (DualExterior R.complexLieAlgebra) where
  toFun g := dualExteriorMap (R.complexAdjoint g).toLinearEquiv
  map_one' := by
    rw [dualExteriorMap_complexAdjoint, inv_one, map_one]
    simp only [transposeMap]
    have h : (((1 : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra).toLinearEquiv :
        R.complexLieAlgebra →ₗ[ℂ] _)) = LinearMap.id := rfl
    rw [h, LinearMap.dualMap_id, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id,
      Module.End.one_eq_id]
  map_mul' g h := by
    simp only [dualExteriorMap_complexAdjoint, transposeMap_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp only [mul_inv_rev, map_mul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LieEquiv.coe_toLinearEquiv]
    rfl

theorem dualExteriorAdjoint_apply (g : G) :
    R.dualExteriorAdjoint g = dualExteriorMap (R.complexAdjoint g).toLinearEquiv :=
  rfl

theorem dualExteriorAdjoint_eq_transposeMap (g : G) :
    R.dualExteriorAdjoint g =
      transposeMap ((R.complexAdjoint g⁻¹).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _) :=
  R.dualExteriorMap_complexAdjoint g

/-- Every linear coefficient `g ↦ ℓ(Λ(Ad(g)^{-*}) ω)` of `Λ 𝔤_ℂ^*` is continuous. -/
theorem continuous_dualExteriorAdjoint_coefficient (ω : DualExterior R.complexLieAlgebra)
    (ℓ : Module.Dual ℂ (DualExterior R.complexLieAlgebra)) :
    Continuous fun g : G => ℓ (R.dualExteriorAdjoint g ω) := by
  induction ω using CliffordAlgebra.left_induction generalizing ℓ with
  | algebraMap r =>
    simp only [dualExteriorAdjoint_apply, dualExteriorMap_apply, AlgHom.commutes]
    exact continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact (ha ℓ).add (hb ℓ)
  | ι_mul ω φ ih =>
    let b := Module.finBasis ℂ R.complexLieAlgebra
    have key (g : G) : ℓ (R.dualExteriorAdjoint g (ExteriorAlgebra.ι ℂ φ * ω)) =
        ∑ i, φ (R.complexAdjoint g⁻¹ (b i)) *
          (ℓ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b.coord i)))
            (R.dualExteriorAdjoint g ω) := by
      rw [dualExteriorAdjoint_apply, dualExteriorMap_ι_mul, ← dualExteriorAdjoint_apply]
      conv_lhs => rw [← b.sum_dual_apply_smul_coord
        (φ ∘ₗ ((R.complexAdjoint g).toLinearEquiv.symm : R.complexLieAlgebra →ₗ[ℂ] _))]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, smul_eq_mul, LinearEquiv.coe_coe]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      exact R.complexAdjoint_symm_apply g (b i)
    change Continuous fun g : G => ℓ (R.dualExteriorAdjoint g (ExteriorAlgebra.ι ℂ φ * ω))
    simp_rw [key]
    exact continuous_finsetSum _ fun i _ =>
      ((R.continuous_apply_complexAdjoint φ (b i)).comp continuous_inv).mul (ih _)

/-- The derivative of `t ↦ φ(Ad(exp(t Z)) y)` at `0` is `φ(⁅1 ⊗ Z, y⁆)`. -/
theorem hasDerivAt_complexAdjoint_exp_smul_coefficient (Z : R.lieAlgebra)
    (y : R.complexLieAlgebra) (φ : Module.Dual ℂ R.complexLieAlgebra) :
    HasDerivAt (fun t : ℝ => φ (R.complexAdjoint (R.exp (t • Z)) y))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, y⁆) 0 := by
  let b := Module.finBasis ℂ R.complexLieAlgebra
  let e := LinearMap.toMatrixAlgEquiv b
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Z)
  let F := (φ.comp (LinearMap.applyₗ (R := ℂ) y)).comp e.symm.toLinearMap
  have heq (t : ℝ) :
      e (R.complexAdjointUnits (R.exp (t • Z)) : Module.End ℂ R.complexLieAlgebra) =
        NormedSpace.exp (t • e D) := by
    rw [R.complexAdjointUnits_exp]
    change LinearMap.toMatrix b b (expAd R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (t • Z))) = _
    rw [toMatrix_expAd]
    have ht : (1 : ℂ) ⊗ₜ[ℝ] (t • Z) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1
    rw [ht, map_smul, map_smul]
    rfl
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (e D) 0
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
  have hFd := (F.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hfun (t : ℝ) : φ (R.complexAdjoint (R.exp (t • Z)) y) =
      F (NormedSpace.exp (t • e D)) := by
    rw [← heq t]
    simp [F]
    rfl
  have hvalue : F (e D) = φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, y⁆ := by
    simp [F, D, LieAlgebra.ad_apply]
  change HasDerivAt (fun t : ℝ => F (NormedSpace.exp (t • e D))) (F (e D)) 0 at hFd
  simp_rw [hfun]
  simpa only [hvalue] using hFd

/-- **The derivative of `Λ(Ad(exp(t Z))^{-*})`**: along `t ↦ exp(t Z)`, the coefficient
`ℓ(Λ(Ad(exp(t Z))^{-*}) ω)` has derivative `ℓ(λ(1 ⊗ Z) ω)` at `0`, where `λ(x)` is the
derivation of `Λ 𝔤_ℂ^*` extending `φ ↦ -φ ∘ ad x` (`Langlands.CliffordWigner.lam`, for any
basis `e`). -/
theorem hasDerivAt_dualExteriorAdjoint_exp_coefficient (Z : R.lieAlgebra) {κ : Type*}
    [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra)
    (ω : DualExterior R.complexLieAlgebra)
    (ℓ : Module.Dual ℂ (DualExterior R.complexLieAlgebra)) :
    HasDerivAt (fun t : ℝ => ℓ (R.dualExteriorAdjoint (R.exp (t • Z)) ω))
      (ℓ (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e
        ((1 : ℂ) ⊗ₜ[ℝ] Z) ω)) 0 := by
  have h0 : (fun t : ℝ => ((R.complexAdjoint (R.exp (t • Z))⁻¹).toLinearEquiv.toLinearMap :
      Module.End ℂ R.complexLieAlgebra)) 0 = 1 := by
    refine LinearMap.ext fun y => ?_
    simp only [zero_smul, R.exp_zero, inv_one, map_one]
    rfl
  have hh : ∀ (y : R.complexLieAlgebra) (φ : Module.Dual ℂ R.complexLieAlgebra),
      HasDerivAt (fun t : ℝ => φ ((R.complexAdjoint (R.exp (t • Z))⁻¹).toLinearEquiv.toLinearMap y))
        (-φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, y⁆) 0 := by
    intro y φ
    have h' : HasDerivAt (fun t : ℝ => φ (R.complexAdjoint (R.exp (t • Z)) y))
        (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, y⁆) (-0) := by
      rw [neg_zero]
      exact R.hasDerivAt_complexAdjoint_exp_smul_coefficient Z y φ
    have := h'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    convert this using 1
    · funext t
      simp only [Function.comp_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, neg_smul,
        R.exp_neg]
    · simp
  have := hasDerivAt_transposeMap e ((1 : ℂ) ⊗ₜ[ℝ] Z) _ h0 hh ω ℓ
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg (fun T : Module.End ℂ (DualExterior R.complexLieAlgebra) => ℓ (T ω))
    (R.dualExteriorAdjoint_eq_transposeMap _)

/-- **`Λ(D_ℂ^*)` intertwines `g` with `σ g`**: for `σ` the identity or `g ↦ s(g)⁻¹` with
differential `D`, `Λ(D_ℂ^*) Λ(Ad(g)^{-*}) = Λ(Ad(σ g)^{-*}) Λ(D_ℂ^*)`. -/
theorem transposeMap_diff_mul_dualExteriorAdjoint (σ : R.SmoothKAutomorphism)
    (hσ : R.IsIdOrInvolutionInverse σ) (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X)) (g : G) :
    transposeMap (D.baseChange ℂ) * R.dualExteriorAdjoint g =
      R.dualExteriorAdjoint (σ.toMulEquiv g) * transposeMap (D.baseChange ℂ) := by
  have h := baseChange_diff_comp_complexAdjoint σ hσ D hD (σ.toMulEquiv g⁻¹)
  rw [apply_apply_of_isIdOrInvolutionInverse σ hσ D hD, map_inv σ.toMulEquiv g] at h
  rw [dualExteriorAdjoint_eq_transposeMap, dualExteriorAdjoint_eq_transposeMap, transposeMap_comp,
    transposeMap_comp]
  exact congrArg transposeMap h.symm

/-- `Λ(D_ℂ^*)² = 1` for `σ` the identity or `g ↦ s(g)⁻¹` with differential `D`. -/
theorem transposeMap_diff_mul_self (σ : R.SmoothKAutomorphism)
    (hσ : R.IsIdOrInvolutionInverse σ) (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X)) :
    transposeMap (D.baseChange ℂ) * transposeMap (D.baseChange ℂ) = 1 := by
  rw [transposeMap_comp, baseChange_diff_comp_self σ hσ D hD]
  simp only [transposeMap]
  rw [LinearMap.dualMap_id, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id, Module.End.one_eq_id]

/-! ## The matrix of `K` on `W ⊗ Λ 𝔤_ℂ^*` -/

section KMatrix

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ιW ιΛ : Type*} [Fintype ιW] [DecidableEq ιW]
  [Fintype ιΛ] [DecidableEq ιΛ]

/-- **The matrix `E(k)` of `k ↦ ρ(k) ⊗ Λ(Ad(k)^{-*})`** on `W ⊗ Λ 𝔤_ℂ^*`, in the tensor
product basis `bW ⊗ bΛ`, as a monoid homomorphism `K → Mat`. -/
def koszulKMatrix (ρ : Representation ℂ R.maximalCompact W) (bW : Module.Basis ιW ℂ W)
    (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra)) :
    R.maximalCompact →* Matrix (ιW × ιΛ) (ιW × ιΛ) ℂ :=
  (LinearMap.toMatrixAlgEquiv (bW.tensorProduct bΛ)).toRingEquiv.toMonoidHom.comp
    (ρ.tprod (R.dualExteriorAdjoint.comp R.maximalCompact.subtype))

theorem koszulKMatrix_eq_toMatrix (ρ : Representation ℂ R.maximalCompact W)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (k : R.maximalCompact) :
    R.koszulKMatrix ρ bW bΛ k = LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
      (TensorProduct.map (ρ k) (R.dualExteriorAdjoint k)) := by
  refine Matrix.ext fun i j => ?_
  change LinearMap.toMatrixAlgEquiv (bW.tensorProduct bΛ)
    ((ρ.tprod (R.dualExteriorAdjoint.comp R.maximalCompact.subtype)) k) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Representation.tprod_apply]
  rfl

theorem koszulKMatrix_apply (ρ : Representation ℂ R.maximalCompact W)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (k : R.maximalCompact) (a b : ιW × ιΛ) :
    R.koszulKMatrix ρ bW bΛ k a b = bW.coord a.1 (ρ k (bW b.1)) *
      bΛ.coord a.2 (R.dualExteriorAdjoint k (bΛ b.2)) := by
  rw [koszulKMatrix_eq_toMatrix, TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply]

/-- The entries of `E(k)` are continuous on `K` when the linear coefficients of `ρ` are. -/
theorem continuous_koszulKMatrix_apply (ρ : Representation ℂ R.maximalCompact W)
    (hρ : ∀ (v : W) (ℓ : W →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (a b : ιW × ιΛ) : Continuous fun k => R.koszulKMatrix ρ bW bΛ k a b := by
  simp_rw [koszulKMatrix_apply]
  exact (hρ (bW b.1) (bW.coord a.1)).mul
    ((R.continuous_dualExteriorAdjoint_coefficient (bΛ b.2) (bΛ.coord a.2)).comp
      continuous_subtype_val)

omit [Fintype ιW] [Fintype ιΛ] in
/-- The entries of the matrix of `A ⊗ 1 + 1 ⊗ B` in a tensor product basis. -/
theorem toMatrix_rTensor_add_lTensor_apply {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ]
    [Fintype ιW] [Fintype ιΛ] (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ Λ)
    (A : Module.End ℂ W) (B : Module.End ℂ Λ) (a b : ιW × ιΛ) :
    LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (LinearMap.rTensor Λ A + LinearMap.lTensor W B) a b =
      bW.coord a.1 (A (bW b.1)) * (if a.2 = b.2 then 1 else 0) +
        (if a.1 = b.1 then 1 else 0) * bΛ.coord a.2 (B (bΛ b.2)) := by
  rw [map_add, Matrix.add_apply, LinearMap.rTensor, LinearMap.lTensor, TensorProduct.toMatrix_map,
    TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, Matrix.one_apply, Matrix.one_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply]

/-- **The derivative of `E` along `exp(t Z)`**: if `t ↦ ρ(exp(t Z))` has derivative `A` at `0`
coefficientwise, then `t ↦ E(exp(t Z))` has derivative the matrix of
`A ⊗ 1 + 1 ⊗ λ(1 ⊗ Z)` at `0`. -/
theorem hasDerivAt_koszulKMatrix_apply (ρ : Representation ℂ R.maximalCompact W)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (Z : R.lieAlgebra) (hZ : ∀ t : ℝ, R.exp (t • Z) ∈ R.maximalCompact) (A : Module.End ℂ W)
    (hA : ∀ (v : W) (ℓ : W →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (ρ ⟨R.exp (t • Z), hZ t⟩ v)) (ℓ (A v)) 0)
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) (a b : ιW × ιΛ) :
    HasDerivAt (fun t : ℝ => R.koszulKMatrix ρ bW bΛ ⟨R.exp (t • Z), hZ t⟩ a b)
      (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (LinearMap.rTensor _ A + LinearMap.lTensor W
          (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e
            ((1 : ℂ) ⊗ₜ[ℝ] Z))) a b) 0 := by
  have h1 : (⟨R.exp ((0 : ℝ) • Z), hZ 0⟩ : R.maximalCompact) = 1 :=
    Subtype.ext (by simp [R.exp_zero])
  have hW0 : bW.coord a.1 (ρ ⟨R.exp ((0 : ℝ) • Z), hZ 0⟩ (bW b.1)) =
      if a.1 = b.1 then 1 else 0 := by
    rw [h1, map_one, Module.End.one_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hΛ0 : bΛ.coord a.2 (R.dualExteriorAdjoint (R.exp ((0 : ℝ) • Z)) (bΛ b.2)) =
      if a.2 = b.2 then 1 else 0 := by
    rw [zero_smul, R.exp_zero, map_one, Module.End.one_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hd := (hA (bW b.1) (bW.coord a.1)).mul
    (R.hasDerivAt_dualExteriorAdjoint_exp_coefficient Z e (bΛ b.2) (bΛ.coord a.2))
  beta_reduce at hd
  rw [hW0, hΛ0] at hd
  rw [toMatrix_rTensor_add_lTensor_apply]
  simp_rw [koszulKMatrix_apply]
  exact hd

/-- The entries of `E` are continuous on `K` for a `(𝔤_ℂ, K)`-module `(ρ, π)`. -/
theorem continuous_koszulKMatrix_apply_of_isGKModule {ρ : Representation ℂ R.maximalCompact W}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} (hρπ : R.IsGKModule ρ π)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (a b : ιW × ιΛ) : Continuous fun k => R.koszulKMatrix ρ bW bΛ k a b :=
  R.continuous_koszulKMatrix_apply ρ hρπ.2.1 bW bΛ a b

/-- **The derivative of `E` along `exp(t Z)`, `Z ∈ 𝔨₀`, for a `(𝔤_ℂ, K)`-module `(ρ, π)`**: the
matrix of `π(1 ⊗ Z) ⊗ 1 + 1 ⊗ λ(1 ⊗ Z)`. -/
theorem hasDerivAt_koszulKMatrix_apply_of_isGKModule {ρ : Representation ℂ R.maximalCompact W}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} (hρπ : R.IsGKModule ρ π)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    {Z : R.lieAlgebra} (hZ : Z ∈ R.realKAlgebra)
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) (a b : ιW × ιΛ) :
    HasDerivAt (fun t : ℝ => R.koszulKMatrix ρ bW bΛ (R.maximalCompactOneParameter hZ t) a b)
      (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (LinearMap.rTensor _ (π ((1 : ℂ) ⊗ₜ[ℝ] Z)) + LinearMap.lTensor W
          (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e
            ((1 : ℂ) ⊗ₜ[ℝ] Z))) a b) 0 :=
  R.hasDerivAt_koszulKMatrix_apply ρ bW bΛ Z (fun t => (R.maximalCompactOneParameter hZ t).2) _
    (hρπ.2.2.1 _ _ (R.isPairTangent_maximalCompactOneParameter hZ)) e a b

/-- **`Θ E(k) = E(σ k) Θ`** for `Θ` the matrix of `θ_W ⊗ Λ(D_ℂ^*)`, when `θ_W ρ(k) = ρ(σ k) θ_W`. -/
theorem toMatrix_map_mul_koszulKMatrix (ρ : Representation ℂ R.maximalCompact W)
    (bW : Module.Basis ιW ℂ W) (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))
    (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θW : Module.End ℂ W) (hθ : ∀ k, θW * ρ k = ρ (σ.kRestrict k) * θW) (k : R.maximalCompact) :
    LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (TensorProduct.map θW (transposeMap (D.baseChange ℂ))) * R.koszulKMatrix ρ bW bΛ k =
      R.koszulKMatrix ρ bW bΛ (σ.kRestrict k) *
        LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
          (TensorProduct.map θW (transposeMap (D.baseChange ℂ))) := by
  have h : TensorProduct.map θW (transposeMap (D.baseChange ℂ)) *
      TensorProduct.map (ρ k) (R.dualExteriorAdjoint k) =
      TensorProduct.map (ρ (σ.kRestrict k)) (R.dualExteriorAdjoint (σ.kRestrict k : G)) *
        TensorProduct.map θW (transposeMap (D.baseChange ℂ)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, hθ,
      SmoothKAutomorphism.coe_kRestrict_apply,
      R.transposeMap_diff_mul_dualExteriorAdjoint σ hσ D hD]
  rw [koszulKMatrix_eq_toMatrix, koszulKMatrix_eq_toMatrix]
  exact (LinearMap.toMatrix_mul _ _ _).symm.trans
    ((congrArg (LinearMap.toMatrix _ _) h).trans (LinearMap.toMatrix_mul _ _ _))

end KMatrix

/-! ## The Harish-Chandra module of a finite-dimensional representation -/

section FiniteDimensional

variable (F : HilbertRepresentation G) [FiniteDimensional ℂ F.Space]

/-- An operator `T` of `F.Space` as an operator of the Harish-Chandra space of `F`, which is
all of `F.Space` (`harishChandraSpace_eq_top_of_finiteDimensional`). -/
def harishChandraRestrict (T : F.Space →ₗ[ℂ] F.Space) :
    Module.End ℂ (harishChandraSpace R F.toFrechet) :=
  T.restrict fun x _ => by
    rw [R.harishChandraSpace_eq_top_of_finiteDimensional F]
    trivial

@[simp] theorem coe_harishChandraRestrict_apply (T : F.Space →ₗ[ℂ] F.Space)
    (x : harishChandraSpace R F.toFrechet) :
    ((R.harishChandraRestrict F T x : harishChandraSpace R F.toFrechet) : F.toFrechet.Space) =
      T (x : F.toFrechet.Space) :=
  rfl

theorem harishChandraRestrict_mul (T S : F.Space →ₗ[ℂ] F.Space) :
    R.harishChandraRestrict F (T * S) =
      R.harishChandraRestrict F T * R.harishChandraRestrict F S :=
  rfl

/-- The trace of `T` on the Harish-Chandra space is its trace on `F.Space`. -/
theorem trace_harishChandraRestrict (T : F.Space →ₗ[ℂ] F.Space) :
    LinearMap.trace ℂ _ (R.harishChandraRestrict F T) = LinearMap.trace ℂ F.Space T :=
  LinearMap.trace_restrict_eq_of_forall_mem _ T fun x => by
    rw [R.harishChandraSpace_eq_top_of_finiteDimensional F]
    trivial

variable {F} {ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}

/-- The action of `K` on the Harish-Chandra module of `F` is the restriction of `F`. -/
theorem eq_harishChandraRestrict_of_isHarishChandraModuleOf
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF) (k : R.maximalCompact) :
    ρF k = R.harishChandraRestrict F (F.action k).toLinearMap :=
  LinearMap.ext fun x => Subtype.ext (hF.1 k x)

omit [FiniteDimensional ℂ F.Space] in
/-- **Transport of derivatives by an intertwiner of `σ`**: if `θ_F F(g) = F(σ g) θ_F` and
`σ(exp X) = exp(D X)`, then `θ_F` maps a derivative of `F` along `X` to the derivative along
`D X`. -/
theorem hasLieDerivativeFrechet_diff (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θF : F.Space →L[ℂ] F.Space)
    (hθ : ∀ g : G, θF ∘L F.action g = F.action (σ.toMulEquiv g) ∘L θF)
    {X : R.lieAlgebra} {v w : F.Space} (h : HasLieDerivativeFrechet R F.toFrechet X v w) :
    HasLieDerivativeFrechet R F.toFrechet (D X) (θF v) (θF w) := by
  have hc := ((θF.restrictScalars ℝ).continuous.tendsto w).comp h
  refine hc.congr fun t => ?_
  have h1 := congrArg (fun T : F.Space →L[ℂ] F.Space => T v) (hθ (R.exp (t • X)))
  simp only [ContinuousLinearMap.comp_apply, hD, map_smul] at h1
  show θF (t⁻¹ • (F.action (R.exp (t • X)) v - v)) =
    t⁻¹ • (F.action (R.exp (t • D X)) (θF v) - θF v)
  rw [θF.map_smul_of_tower, map_sub, h1]

/-- `θ_F dF(x) = dF(D_ℂ x) θ_F` on the Harish-Chandra module of `F`. -/
theorem harishChandraRestrict_mul_dF (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θF : F.Space →L[ℂ] F.Space)
    (hθ : ∀ g : G, θF ∘L F.action g = F.action (σ.toMulEquiv g) ∘L θF)
    (x : R.complexLieAlgebra) :
    R.harishChandraRestrict F θF.toLinearMap * dF x =
      dF (D.baseChange ℂ x) * R.harishChandraRestrict F θF.toLinearMap := by
  have key : ∀ X : R.lieAlgebra, R.harishChandraRestrict F θF.toLinearMap * dF ((1 : ℂ) ⊗ₜ X) =
      dF ((1 : ℂ) ⊗ₜ D X) * R.harishChandraRestrict F θF.toLinearMap := by
    intro X
    refine LinearMap.ext fun y => Subtype.ext ?_
    have hy := ((mem_smoothVectorsFrechet_iff R F.toFrechet y).1
      ((mem_harishChandraSpace_iff R F.toFrechet _).1 y.2).2 []).1 X
    simp only [iteratedLieDerivativeFrechet_nil, iteratedLieDerivativeFrechet_cons] at hy
    have h1 := (hasLieDerivativeFrechet_diff R σ D hD θF hθ hy).lieDerivativeFrechet_eq
    simp only [Module.End.mul_apply, coe_harishChandraRestrict_apply]
    rw [hF.2.1, hF.2.1]
    exact h1.symm
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hc' : c ⊗ₜ[ℝ] D X = c • ((1 : ℂ) ⊗ₜ[ℝ] D X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, hc, hc', map_smul dF, map_smul dF, mul_smul_comm,
      smul_mul_assoc, key]
  | add x y hx hy => rw [map_add dF, map_add, map_add dF, mul_add, hx, hy, add_mul]

/-- `θ_F ρ_F(k) = ρ_F(σ k) θ_F` on the Harish-Chandra module of `F`. -/
theorem harishChandraRestrict_mul_ρF (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (σ : R.SmoothKAutomorphism) (θF : F.Space →L[ℂ] F.Space)
    (hθ : ∀ g : G, θF ∘L F.action g = F.action (σ.toMulEquiv g) ∘L θF)
    (k : R.maximalCompact) :
    R.harishChandraRestrict F θF.toLinearMap * ρF k =
      ρF (σ.kRestrict k) * R.harishChandraRestrict F θF.toLinearMap := by
  rw [R.eq_harishChandraRestrict_of_isHarishChandraModuleOf hF,
    R.eq_harishChandraRestrict_of_isHarishChandraModuleOf hF, ← harishChandraRestrict_mul,
    ← harishChandraRestrict_mul]
  congr 1
  refine LinearMap.ext fun y => ?_
  have h1 := congrArg (fun T : F.Space →L[ℂ] F.Space => T y) (hθ (k : G))
  simpa using h1

/-- `θ_F² = 1` on the Harish-Chandra module of `F`. -/
theorem harishChandraRestrict_mul_self (θF : F.Space →L[ℂ] F.Space)
    (hθ2 : θF ∘L θF = ContinuousLinearMap.id ℂ F.Space) :
    R.harishChandraRestrict F θF.toLinearMap * R.harishChandraRestrict F θF.toLinearMap = 1 := by
  refine LinearMap.ext fun y => Subtype.ext ?_
  have h1 := congrArg (fun T : F.Space →L[ℂ] F.Space => T (y : F.toFrechet.Space)) hθ2
  exact h1

/-- `tr(ρ_F(k) θ_F) = tr(θ_F F(k))`. -/
theorem trace_ρF_mul_harishChandraRestrict (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (θF : F.Space →L[ℂ] F.Space) (k : R.maximalCompact) :
    LinearMap.trace ℂ _ (ρF k * R.harishChandraRestrict F θF.toLinearMap) =
      LinearMap.trace ℂ F.Space (θF ∘L F.action k).toLinearMap := by
  rw [LinearMap.trace_mul_comm, R.eq_harishChandraRestrict_of_isHarishChandraModuleOf hF,
    ← harishChandraRestrict_mul, trace_harishChandraRestrict]
  rfl

/-- **The supertrace at `k`**: with `Q` the projection of `𝔤_ℂ` onto `𝔭_ℂ` along `𝔨_ℂ` and `γ`
the grade involution of `Λ 𝔤_ℂ^*`,
`tr((ρ_F(k) θ_F) ⊗ (γ Λ(Q^*) Λ(Ad(k)^{-*}) Λ(D_ℂ^*)))` is the Lefschetz density of
`(F, θ_F)` for `D_ℂ` at `k`. -/
theorem trace_map_eq_lefschetzDensity (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θF : F.Space →L[ℂ] F.Space) (k : R.maximalCompact) :
    LinearMap.trace ℂ _ (TensorProduct.map (ρF k * R.harishChandraRestrict F θF.toLinearMap)
      (gradeInv R.complexLieAlgebra *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection) *
        R.dualExteriorAdjoint k * transposeMap (D.baseChange ℂ))) =
      R.lefschetzDensity F θF (D.baseChange ℂ) k := by
  have : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  rw [LinearMap.trace_tensorProduct', R.trace_ρF_mul_harishChandraRestrict hF θF k,
    dualExteriorAdjoint_eq_transposeMap,
    show ∀ a b c d : Module.End ℂ (DualExterior R.complexLieAlgebra),
      a * b * c * d = a * b * (c * d) from fun a b c d => mul_assoc _ _ _,
    transposeMap_comp, trace_gradeInv_mul_transposeMap,
    det_one_sub_diff_comp_projection σ hσ D hD, lefschetzDensity]

end FiniteDimensional

end Langlands.RealReductive.RealReductiveGroup
