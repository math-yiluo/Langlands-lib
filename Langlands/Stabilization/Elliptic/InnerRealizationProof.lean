import Langlands.Stabilization.Elliptic.InnerRealization
import Langlands.Stabilization.Elliptic.InnerRealizationDualProof

/-! # Inner classes of realizing isomorphisms for matrices conjugating the L-groups

A matrix `x` with `(x, 1) 𝒢 (x, 1)⁻¹ = 𝒢'` conjugates the dual group of `𝒢` onto the dual
group of `𝒢'`, so `InnerRealizationStatement` is the special case of
`InnerRealizationDualStatement` in which `x` and `x'` conjugate the whole L-groups. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open Endoscopy.Generic Endoscopy.Parameter
open scoped Pointwise

set_option autoImplicit false

/-- If conjugation by `(x, 1)` carries the matrix L-group `𝒢` onto `𝒢'`, then conjugation by `x`
carries the dual group of `𝒢` onto the dual group of `𝒢'`. -/
theorem conj_mem_dual_iff_of_conj_eq {W : Type} [Group W] {n : ℕ}
    {𝒢 𝒢' : Subgroup (ComplexGL n × W)}
    {c : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (𝒢 : Set (ComplexGL n × W)))}
    {c' : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (𝒢' : Set (ComplexGL n × W)))}
    (x : ComplexGL n) (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • 𝒢 = 𝒢')
    (y : ComplexGL n) :
    x * y * x⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup W).dual ↔
      y ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup W).dual := by
  subst hx
  change MonoidHom.inl (ComplexGL n) W (x * y * x⁻¹) ∈
      ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • 𝒢 ↔
    MonoidHom.inl (ComplexGL n) W y ∈ 𝒢
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul]
  have key : (MonoidHom.inl (ComplexGL n) W x)⁻¹ * MonoidHom.inl (ComplexGL n) W (x * y * x⁻¹) *
      (MonoidHom.inl (ComplexGL n) W x)⁻¹⁻¹ = MonoidHom.inl (ComplexGL n) W y := by
    rw [inv_inv, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    group
  rw [key]

/-- Proof of `InnerRealizationStatement`: its hypotheses on `x` and `x'` imply those of
`InnerRealizationDualStatement` by `conj_mem_dual_iff_of_conj_eq`. -/
theorem innerRealization : InnerRealizationStatement :=
  fun hH hH' M M' e e' x x' hx hx' R R' =>
    innerRealizationDual hH hH' M M' e e' x x' (conj_mem_dual_iff_of_conj_eq x hx)
      (conj_mem_dual_iff_of_conj_eq x' hx') R R'

end Langlands.Stabilization.Elliptic
