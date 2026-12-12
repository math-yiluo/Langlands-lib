import Langlands.Representation.RealReductive.ComplexLefschetzDensityDeterminantStatement
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Comparison of the complex and real split determinants -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Langlands.Shimura.ClozelRealPlace LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

theorem complexLefschetzDensityDeterminant (n : ℕ) :
    ComplexLefschetzDensityDeterminantStatement n := by
  intro σ R hR hdagger dθ hθ D hD k
  let A := MatrixAlgebra n
  let P := LinearMap.ker (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))
  have hLie (X : A) : X ∈ R.lieAlgebra := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have := moduleNormedRing_completeSpace A
    exact R.mem_lieAlgebra.mpr fun t => ⟨expUnit A (t • X), by rw [hR, coe_expUnit]⟩
  have hp (X : R.lieAlgebra) : X ∈ R.pSpace ↔ (X : A) ∈ P := by
    rw [R.mem_pSpace, hdagger]
    change (compactInvolution n) (X : A) = X ↔ (X : A) - (compactInvolution n) (X : A) = 0
    rw [sub_eq_zero, eq_comm]
  let incl : R.pSpace →ₗ[ℝ] A := R.lieAlgebra.toSubmodule.subtype ∘ₗ R.pSpace.subtype
  let p := incl.codRestrict P fun X => (hp X.val).mp X.2
  have hpBij : Function.Bijective p := by
    constructor
    · intro X Y h
      exact Subtype.ext (Subtype.ext (congrArg (fun V : P => (V : A)) h))
    · intro Y
      let X : R.lieAlgebra := ⟨Y, hLie Y⟩
      exact ⟨⟨X, (hp X).mpr Y.2⟩, Subtype.ext rfl⟩
  let e := LinearEquiv.ofBijective p hpBij
  let lift : A →ₗ[ℝ] R.lieAlgebra := LinearMap.id.codRestrict R.lieAlgebra.toSubmodule hLie
  let E := lift ∘ₗ (-σ.linear) ∘ₗ R.lieAlgebra.toSubmodule.subtype
  have hθE : dθ = E.baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    have ht (Y : R.lieAlgebra) : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, ht X, map_smul, hθ X (E X) rfl, ← ht]
  let π := R.pSpace.projectionOnto R.realKAlgebra.toSubmodule R.isCompl_realKAlgebra_pSpace.symm
  let g := k.val⁻¹
  let M : R.pSpace →ₗ[ℝ] R.pSpace :=
    1 - π ∘ₗ (R.adjoint g).toLinearMap ∘ₗ E ∘ₗ R.pSpace.subtype
  have hM : M = e.symm.conj (D k⁻¹) := by
    apply LinearMap.ext
    intro X
    let Z := e.symm (D k⁻¹ (e X))
    have hz : ((Z.val : R.lieAlgebra) : A) = ((X.val : R.lieAlgebra) : A) +
        σ.twistLinear g ((X.val : R.lieAlgebra) : A) := by
      have h := congrArg Subtype.val (e.apply_symm_apply (D k⁻¹ (e X)))
      exact h.trans (hD k⁻¹ (e X))
    have hy : R.adjoint g (E X.val) = (X - Z : R.pSpace).val := by
      apply Subtype.ext
      rw [R.coe_adjoint_apply, hR]
      change (g : A) * (-σ (X.val : A)) * (g⁻¹ : ComplexGroup n).val =
        (X.val : A) - (Z.val : A)
      rw [hz, AlgebraInvolution.twistLinear_apply, mul_neg, neg_mul]
      abel
    change X - π (R.adjoint g (E X.val)) = Z
    rw [hy, Submodule.projectionOnto_apply_left]
    abel
  have hBase : M.baseChange ℂ =
      1 - R.complexPProjection ∘ₗ (R.complexAdjoint g).toLinearEquiv.toLinearMap ∘ₗ
        dθ ∘ₗ R.complexPInclusion := by
    rw [show M = 1 - π ∘ₗ (R.adjoint g).toLinearMap ∘ₗ E ∘ₗ R.pSpace.subtype from rfl,
      LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp, LinearMap.baseChange_comp, ← hθE]
    rfl
  change (1 - R.complexPProjection ∘ₗ (R.complexAdjoint g).toLinearEquiv.toLinearMap ∘ₗ
    dθ ∘ₗ R.complexPInclusion).det = Complex.ofReal (D k⁻¹).det
  rw [← hBase, LinearMap.det_baseChange, hM, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj]
  rfl

end Langlands.RealReductive
