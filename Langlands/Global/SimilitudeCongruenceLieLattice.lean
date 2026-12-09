import Langlands.Algebra.RegularTrace
import Langlands.Global.FiniteAdelicLatticeIntersection
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # The trace Gram determinant of a congruence Lie lattice -/

noncomputable section

open Module
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Algebra

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- The congruence Lie lattice viewed as an integral submodule of the rational Lie algebra. -/
def congruenceLieLatticeInLie (σ : AlgebraInvolution ℚ B) (Λ : Subring B) (N : ℕ) :
    Submodule ℤ σ.lieAlgebra :=
  (scaledLattice Λ N).comap (σ.lieAlgebra.subtype.restrictScalars ℤ)

theorem map_congruenceLieLatticeInLie (σ : AlgebraInvolution ℚ B) (Λ : Subring B) (N : ℕ) :
    (σ.congruenceLieLatticeInLie Λ N).map (σ.lieAlgebra.subtype.restrictScalars ℤ) =
      σ.congruenceLieLattice Λ N := by
  ext x
  change (∃ y : σ.lieAlgebra, (y : B) ∈ scaledLattice Λ N ∧ (y : B) = x) ↔
    x ∈ scaledLattice Λ N ∧ x ∈ σ.lieAlgebra
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨hy, y.2⟩, fun ⟨h, hx⟩ => ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- The two realizations of the congruence Lie lattice have the same integral vectors. -/
def congruenceLieLatticeEquiv (σ : AlgebraInvolution ℚ B) (Λ : Subring B) (N : ℕ) :
    σ.congruenceLieLatticeInLie Λ N ≃ₗ[ℤ] σ.congruenceLieLattice Λ N :=
  ((σ.congruenceLieLatticeInLie Λ N).equivMapOfInjective
    (σ.lieAlgebra.subtype.restrictScalars ℤ) Subtype.val_injective).trans
      (LinearEquiv.ofEq _ _ (σ.map_congruenceLieLatticeInLie Λ N))

@[simp] theorem congruenceLieLatticeEquiv_symm_val (σ : AlgebraInvolution ℚ B)
    (Λ : Subring B) (N : ℕ) (x : σ.congruenceLieLattice Λ N) :
    (((σ.congruenceLieLatticeEquiv Λ N).symm x : σ.lieAlgebra) : B) = (x : B) := by
  let e := σ.congruenceLieLatticeEquiv Λ N
  exact congrArg Subtype.val (e.apply_symm_apply x)

theorem scaledLattice_isLattice (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : Submodule.IsLattice ℚ (scaledLattice Λ N) := by
  let L := Λ.toAddSubgroup.toIntSubmodule
  let : Submodule.IsLattice ℚ L := ⟨(Submodule.fg_iff_addSubgroup_fg L).mpr hfg, hspan⟩
  let u := Units.mk0 (N : ℚ) (Nat.cast_ne_zero.mpr hN)
  have h : scaledLattice Λ N = u • L := by
    ext x
    change (∃ y ∈ L, (N : ℤ) • y = x) ↔ ∃ y ∈ L, (N : ℚ) • y = x
    simp only [Nat.cast_smul_eq_nsmul]
  rw [h]
  infer_instance

/-- The congruence Lie lattice spans the rational Lie algebra. -/
theorem congruenceLieLatticeInLie_isLattice (σ : AlgebraInvolution ℚ B) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ N) := by
  let : Submodule.IsLattice ℚ (scaledLattice Λ N) := scaledLattice_isLattice Λ hfg hspan hN
  obtain ⟨hfin, hsp⟩ := inf_restrictScalars_fg_span (scaledLattice Λ N) σ.lieAlgebra
  have himage : σ.lieAlgebra.subtype '' (σ.congruenceLieLatticeInLie Λ N : Set σ.lieAlgebra) =
      (σ.congruenceLieLattice Λ N : Set B) := by
    exact congrArg SetLike.coe (σ.map_congruenceLieLatticeInLie Λ N)
  constructor
  · apply Submodule.fg_of_fg_map_injective
      (f := σ.lieAlgebra.subtype.restrictScalars ℤ) Subtype.val_injective
    exact σ.map_congruenceLieLatticeInLie Λ N ▸ hfin
  · apply Submodule.map_injective_of_injective σ.lieAlgebra.injective_subtype
    rw [Submodule.map_span, himage, Submodule.map_top, Submodule.range_subtype]
    exact hsp

private theorem toAddSubgroup_eq_closure_extendOfIsLattice {V : Type*}
    [AddCommGroup V] [Module ℚ V] (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    {ι : Type*} (b : Basis ι ℤ L) :
    L.toAddSubgroup = AddSubgroup.closure (Set.range (b.extendOfIsLattice ℚ)) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  congr 1
  have he : Set.range (b.extendOfIsLattice ℚ) = L.subtype '' Set.range b := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact b.extendOfIsLattice_apply ℚ i
  rw [he, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Under a full-rank inclusion of congruence Lie lattices the absolute trace Gram
determinant scales by the square of the additive relative index. -/
theorem abs_traceGramDet_eq_relIndex_sq (σ : AlgebraInvolution ℚ B)
    (Λ₁ Λ₂ : Subring B) (N : ℕ)
    [Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ₁ N)]
    [Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ₂ N)]
    (hΛ : Λ₁ ≤ Λ₂) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b₁ : Basis ι ℤ (σ.congruenceLieLattice Λ₁ N))
    (b₂ : Basis κ ℤ (σ.congruenceLieLattice Λ₂ N)) :
    |traceGramDet (fun i => (b₁ i : B))| =
      ((σ.congruenceLieLattice Λ₁ N).toAddSubgroup.relIndex
        (σ.congruenceLieLattice Λ₂ N).toAddSubgroup : ℚ) ^ 2 *
        |traceGramDet (fun j => (b₂ j : B))| := by
  let L₁ := σ.congruenceLieLatticeInLie Λ₁ N
  let L₂ := σ.congruenceLieLatticeInLie Λ₂ N
  have hL : L₁ ≤ L₂ := Submodule.comap_mono (Submodule.map_mono (show
    Λ₁.toAddSubgroup.toIntSubmodule ≤ Λ₂.toAddSubgroup.toIntSubmodule from hΛ))
  let u₁ := b₁.map (σ.congruenceLieLatticeEquiv Λ₁ N).symm
  let u₂ := b₂.map (σ.congruenceLieLatticeEquiv Λ₂ N).symm
  let q : ι ≃ κ := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis (u₁.extendOfIsLattice ℚ)).symm.trans
      (Module.finrank_eq_card_basis (u₂.extendOfIsLattice ℚ)))
  let u₂' := u₂.reindex q.symm
  let v₁ := u₁.extendOfIsLattice ℚ
  let v₂ := u₂'.extendOfIsLattice ℚ
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁.toAddSubgroup L₂.toAddSubgroup hL v₁ v₂
    (toAddSubgroup_eq_closure_extendOfIsLattice L₁ u₁)
    (toAddSubgroup_eq_closure_extendOfIsLattice L₂ u₂')
  have hidx' : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup =
      (σ.congruenceLieLattice Λ₁ N).toAddSubgroup.relIndex
        (σ.congruenceLieLattice Λ₂ N).toAddSubgroup := by
    rw [← σ.map_congruenceLieLatticeInLie Λ₁ N, ← σ.map_congruenceLieLatticeInLie Λ₂ N,
      Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
      AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective]
  let D := (regularTraceForm ℚ B).comp σ.lieAlgebra.subtype σ.lieAlgebra.subtype
  have hG₁ : (LinearMap.BilinForm.toMatrix v₁ D).det = traceGramDet (fun i => (b₁ i : B)) := by
    congr 1
    ext i j
    simp [v₁, u₁, D]
  have hG₂ : (LinearMap.BilinForm.toMatrix v₂ D).det = traceGramDet (fun j => (b₂ j : B)) := by
    change (LinearMap.BilinForm.toMatrix v₂ D).det = (Matrix.of _).det
    rw [← Matrix.det_submatrix_equiv_self q]
    congr 1
    ext i j
    simp [v₂, u₂', u₂, D]
  rw [← hG₁, ← hG₂, ← hidx', hidx, Basis.det_apply,
    ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix v₂ v₁ D,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, pow_two]
  ac_rfl

end Langlands.Shimura.AlgebraInvolution
