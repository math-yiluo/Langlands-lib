import Langlands.JacquetLanglands.MatchingDiscriminant
import Langlands.Algebra.MatrixSplitDefect
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.GroupScheme.SpecialLinearInnerForm.ConjugationDescent
import Langlands.LinearAlgebra.MatrixSquarefreeCharpolyConjugacy
import Mathlib.RingTheory.Flat.Basic

/-! # The adjoint defect at corresponding regular elliptic elements -/

noncomputable section

namespace Langlands.JacquetLanglands

open BaseChange CentralSimple _root_.Polynomial
open scoped TensorProduct

universe u

section Defect

variable {F L A B : Type u} [Field F] [Field L] [Algebra F L] [Ring A] [Algebra F A]

theorem mem_ker_unitAdjointDefect (g : Aˣ) (x : A) :
    x ∈ (unitAdjointDefect (F := F) g).ker ↔ Commute x (g : A) := by
  rw [LinearMap.mem_ker, unitAdjointDefect_apply, sub_eq_zero]
  constructor
  · intro h
    have h' := congrArg (· * (g : A)) h
    simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      commute_iff_eq, eq_comm] using h'
  · intro h
    rw [← h.eq, mul_assoc x, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

private theorem unitAdjointDefect_map [Ring B] [Algebra F B] (e : A →ₐ[F] B)
    (g : Aˣ) (x : A) :
    e (unitAdjointDefect (F := F) g x) =
      unitAdjointDefect (F := F) (Units.map e.toMonoidHom g) (e x) := by
  simp only [unitAdjointDefect_apply, map_sub, map_mul, ← map_inv, Units.coe_map]
  rfl

private theorem unitAdjointDefect_baseChange (g : Aˣ) :
    (unitAdjointDefect (F := F) g).baseChange L =
      unitAdjointDefect (F := L)
        (Units.map (Algebra.TensorProduct.includeRight (R := F) (A := L)).toMonoidHom g) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    simp only [LinearMap.baseChange_tmul, unitAdjointDefect_apply, ← map_inv, Units.coe_map,
      TensorProduct.tmul_sub]
    change l ⊗ₜ[F] ((g : A) * a * (g⁻¹ : Aˣ).val) - l ⊗ₜ[F] a =
      ((1 : L) ⊗ₜ[F] (g : A)) * (l ⊗ₜ[F] a) *
        ((1 : L) ⊗ₜ[F] (g⁻¹ : Aˣ).val) - l ⊗ₜ[F] a
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem finrank_ker_baseChange {V : Type u} [AddCommGroup V] [Module F V]
    (d : Module.End F V) :
    Module.finrank L (d.baseChange L).ker = Module.finrank F d.ker := by
  have hexact : Function.Exact (d.ker.subtype.baseChange L) (d.baseChange L) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_exact L d.exact_subtype_ker_map
  have hinj : Function.Injective (d.ker.subtype.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) d.ker.subtype Subtype.val_injective
  rw [hexact.linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

private theorem finrank_ker_conj {V W : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (d : Module.End F V) :
    Module.finrank F (e.conj d).ker = Module.finrank F d.ker := by
  have heq : d.ker.map e.toLinearMap = (e.conj d).ker := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply]
    simp [LinearMap.mem_ker]
  rw [← heq, LinearEquiv.finrank_map_eq]

end Defect

section SplitChart

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] {n : ℕ}

private abbrev Mat (K : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- In a splitting chart over the division algebra's finite splitting field, the
division unit is represented by the coefficient extension of the corresponding matrix. -/
theorem exists_corresponding_matrix_chart {g : GeneralLinear n F} {z : Dˣ}
    (h : Corresponds F D g z) :
    let L := finiteGaloisSplittingField F D
    ∃ e : L ⊗[F] D ≃ₐ[L] Mat L n,
      e (1 ⊗ₜ[F] (z : D)) = g.val.map (algebraMap F L) := by
  have hdegree := h.eq_reducedDegree
  subst n
  change ∃ e : finiteGaloisSplittingField F D ⊗[F] D ≃ₐ[finiteGaloisSplittingField F D]
    Mat (finiteGaloisSplittingField F D) (reducedDegree F D), _
  let L := finiteGaloisSplittingField F D
  let e := finiteGaloisSplittingChart F D
  let Z : Mat L (reducedDegree F D) := e (1 ⊗ₜ[F] (z : D))
  let G : Mat L (reducedDegree F D) := g.val.map (algebraMap F L)
  have hZG : Z.charpoly = G.charpoly := by
    change (e (1 ⊗ₜ[F] (z : D))).charpoly = (g.val.map (algebraMap F L)).charpoly
    rw [← reducedCharpoly_map_chart F D e, Matrix.charpoly_map, h.2.2]
  have hG : G.charpoly.Separable := by
    change (g.val.map (algebraMap F L)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact h.1.1.map
  obtain ⟨a, ha⟩ := matrixConj_of_squarefree_charpoly_eq Z G (hZG.symm ▸ hG).squarefree hZG
  let ea : Mat L (reducedDegree F D) ≃ₐ[L] Mat L (reducedDegree F D) :=
    { __ := GroupScheme.SpecialLinearInnerForm.conjugationAlgHom (R := L) a
      invFun := GroupScheme.SpecialLinearInnerForm.conjugationAlgHom (R := L) a⁻¹
      left_inv X := by simp [GroupScheme.SpecialLinearInnerForm.conjugationAlgHom, mul_assoc]
      right_inv X := by simp [GroupScheme.SpecialLinearInnerForm.conjugationAlgHom, mul_assoc] }
  exact ⟨e.trans ea, ha⟩

private theorem chart_conj_unitAdjointDefect {A L : Type u} [Ring A] [Algebra F A]
    [Field L] [Algebra F L] (e : L ⊗[F] A ≃ₐ[L] Mat L n)
    (g : Aˣ) (t : GeneralLinear n L) (h : e (1 ⊗ₜ[F] (g : A)) = t.val) :
    e.toLinearEquiv.conj ((unitAdjointDefect (F := F) g).baseChange L) = adjointDefect t := by
  rw [unitAdjointDefect_baseChange]
  let u := Units.map (Algebra.TensorProduct.includeRight (R := F) (A := L)).toMonoidHom g
  have ht : Units.map e.toAlgHom.toMonoidHom u = t := Units.ext h
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply]
  change e.toAlgHom (unitAdjointDefect (F := L) u (e.symm x)) = _
  rw [unitAdjointDefect_map e.toAlgHom, ht]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, unitAdjointDefect_apply,
    adjointDefect_apply]

/-- Corresponding units have the same adjoint-defect characteristic polynomial.
On the division side the kernel is complementary to the image and has dimension `n`. -/
theorem division_adjointDefect_of_corresponds {g : GeneralLinear n F} {z : Dˣ}
    (h : Corresponds F D g z) :
    let d := unitAdjointDefect (F := F) z
    IsCompl d.ker d.range ∧ Module.finrank F d.ker = n ∧
      d.charpoly = (adjointDefect g).charpoly := by
  let L := finiteGaloisSplittingField F D
  let t : GeneralLinear n L := baseChange F L n g
  have ht : IsRegularSemisimple t := by
    change (g.val.map (algebraMap F L)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact h.1.1.map
  obtain ⟨e, he⟩ := exists_corresponding_matrix_chart h
  let d := unitAdjointDefect (F := F) z
  have hb : e.toLinearEquiv.conj (d.baseChange L) = adjointDefect t :=
    chart_conj_unitAdjointDefect e z t he
  have hdim : Module.finrank F d.ker = n := by
    rw [← finrank_ker_baseChange (L := L) d, ← finrank_ker_conj e.toLinearEquiv,
      hb, finrank_ker_adjointDefect t ht]
  have hcompl : IsCompl d.ker d.range := by
    apply (Submodule.isCompl_iff_disjoint _ _ _).2
    · rw [disjoint_iff_inf_le]
      intro x hx
      have hxker : d x = 0 := LinearMap.mem_ker.mp hx.1
      obtain ⟨y, hy⟩ := hx.2
      have htrans (a : D) :
          adjointDefect t (e (1 ⊗ₜ[F] a)) = e (1 ⊗ₜ[F] d a) := by
        rw [← hb, LinearEquiv.conj_apply_apply]
        change e (d.baseChange L (e.symm (e (1 ⊗ₜ[F] a)))) = _
        rw [e.symm_apply_apply, LinearMap.baseChange_tmul]
      have hzero : e (1 ⊗ₜ[F] x) = 0 := by
        apply (Submodule.mem_bot L).mp
        apply (isCompl_ker_range_adjointDefect t ht).disjoint.le_bot
        refine ⟨LinearMap.mem_ker.mpr ?_, ⟨e (1 ⊗ₜ[F] y), ?_⟩⟩
        · rw [htrans, hxker, TensorProduct.tmul_zero, map_zero]
        · rw [htrans, hy]
      have hι : Function.Injective (Algebra.TensorProduct.includeRight (R := F) (A := L)
          (B := D)) := Algebra.TensorProduct.includeRight_injective (algebraMap F L).injective
      apply (Submodule.mem_bot F).mpr
      apply hι
      apply e.injective
      simpa only [Algebra.TensorProduct.includeRight_apply, map_zero] using hzero
    · rw [add_comm, d.finrank_range_add_finrank_ker]
  have hcF : unitAdjointDefect (F := F) g = adjointDefect g := rfl
  have hc :
      (matrixBaseChangeChart (k := F) (L := L) (I := Fin n)).toLinearEquiv.conj
        ((adjointDefect g).baseChange L) = adjointDefect t := by
    rw [← hcF]
    apply chart_conj_unitAdjointDefect
    rw [matrixBaseChangeChart_tmul, one_smul]
    rfl
  refine ⟨hcompl, hdim, ?_⟩
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange,
    ← LinearEquiv.charpoly_conj e.toLinearEquiv, hb,
    ← LinearEquiv.charpoly_conj (matrixBaseChangeChart (k := F) (L := L) (I := Fin n)).toLinearEquiv,
    hc]

/-- The division-algebra differential has the same determinant as the split Weyl
differential at a corresponding matrix. -/
theorem det_projection_sub_of_corresponds {g : GeneralLinear n F} {z : Dˣ}
    (h : Corresponds F D g z)
    (hcompl : IsCompl (unitAdjointDefect (F := F) z).ker (unitAdjointDefect (F := F) z).range) :
    let d := unitAdjointDefect (F := F) z
    (d.ker.projection d.range hcompl - d).det = weylDiscriminant g := by
  obtain ⟨_, hdim, hc⟩ := division_adjointDefect_of_corresponds h
  exact ((det_projection_sub_of_isCompl _ hcompl).2.trans
    (by rw [hdim, hc]; rfl))

end SplitChart

end Langlands.JacquetLanglands
