import Langlands.Global.AdelesSecondCountable
import Langlands.Global.FiniteAdelicLatticeClosure
import Langlands.Global.SimilitudeLocalCongruenceIndex
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Gram normalization of additive Haar on finite adelic vector spaces -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Module Set
open scoped TensorProduct ENNReal

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "Af" => FiniteAdeles ℚ
local notation "Vf" => (Af ⊗[ℚ] V)

private local instance : TopologicalSpace Vf := moduleTopology Af Vf
private local instance : IsTopologicalAddGroup Vf := IsModuleTopology.isTopologicalAddGroup Af Vf
private local instance : MeasurableSpace Vf := borel Vf
private local instance : BorelSpace Vf := ⟨rfl⟩

private def basisHomeomorph {ι : Type*} [Fintype ι] (b : Basis ι ℚ V) : Vf ≃ₜ (ι → Af) :=
  let e := (b.baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : SecondCountableTopology Vf :=
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  (basisHomeomorph (finBasis ℚ V)).isEmbedding.secondCountableTopology

private def diagonal : V →+ Vf := (TensorProduct.mk ℚ Af V (1 : Af)).toAddMonoidHom

/-- The closure of a diagonal integral lattice in the finite adelic scalar extension. -/
def completedIntegralLattice (L : Submodule ℤ V) : AddSubgroup Vf :=
  (L.toAddSubgroup.map diagonal).topologicalClosure

omit [Module.Finite ℚ V] in
private theorem span_extendOfIsLattice (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    {ι : Type*} (b : Basis ι ℤ L) : Submodule.span ℤ (range (b.extendOfIsLattice ℚ)) = L := by
  have hrange : range (b.extendOfIsLattice ℚ) = L.subtype '' range b := by
    rw [← range_comp]
    congr 1
    funext i
    exact b.extendOfIsLattice_apply ℚ i
  rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem completedIntegralLattice_eq_adelicIntegralSpan
    (L : Submodule ℤ V) [Submodule.IsLattice ℚ L] {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) :
    (completedIntegralLattice L : Set Vf) = adelicIntegralSpan (b.extendOfIsLattice ℚ) := by
  change closure (diagonal '' (L : Set V)) = _
  rw [← closure_intSpan_diagonal, span_extendOfIsLattice]
  rfl

theorem isCompact_isOpen_completedIntegralLattice
    (L : Submodule ℤ V) [Submodule.IsLattice ℚ L] :
    IsCompact (completedIntegralLattice L : Set Vf) ∧ IsOpen (completedIntegralLattice L : Set Vf) := by
  let b := (finBasis ℤ L).extendOfIsLattice ℚ
  let E := basisHomeomorph b
  have hbox : (completedIntegralLattice L : Set Vf) =
      E ⁻¹' (univ.pi fun _ => (integralFiniteAdeles ℚ : Set Af)) := by
    rw [completedIntegralLattice_eq_adelicIntegralSpan L (finBasis ℤ L), adelicIntegralSpan_basis]
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  have hc := isCompact_univ_pi fun _ : Fin (finrank ℤ L) => isCompact_integralFiniteAdeles ℚ
  have ho : IsOpen (univ.pi fun _ : Fin (finrank ℤ L) => (integralFiniteAdeles ℚ : Set Af)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_integralFiniteAdeles ℚ
  rw [hbox]
  exact ⟨E.isCompact_preimage.mpr hc, ho.preimage E.continuous⟩

/-- The finite adelic completion preserves the relative index of nested full lattices. -/
theorem relIndex_completedIntegralLattice
    {J K : Submodule ℤ V} [Submodule.IsLattice ℚ J] [Submodule.IsLattice ℚ K] (hJK : J ≤ K) :
    (completedIntegralLattice J).relIndex (completedIntegralLattice K) =
      J.toAddSubgroup.relIndex K.toAddSubgroup := by
  let Jf := completedIntegralLattice J
  let Kf := completedIntegralLattice K
  have hJ : Jf.comap (diagonal (V := V)) = J.toAddSubgroup := by
    ext x
    change (1 : Af) ⊗ₜ[ℚ] x ∈ (Jf : Set Vf) ↔ x ∈ J
    rw [completedIntegralLattice_eq_adelicIntegralSpan J (finBasis ℤ J),
      diagonal_mem_adelicIntegralSpan_iff, span_extendOfIsLattice]
  have hJfKf : Jf ≤ Kf := AddSubgroup.topologicalClosure_mono (AddSubgroup.map_mono hJK)
  have hKs : K.toAddSubgroup.map diagonal ⊔ Jf = Kf := by
    refine le_antisymm (sup_le (AddSubgroup.le_topologicalClosure _) hJfKf) fun x hx => ?_
    let U := (fun y : Vf => x - y) ⁻¹' (Jf : Set Vf)
    have ho : IsOpen U := (isCompact_isOpen_completedIntegralLattice J).2.preimage
      (continuous_const.sub continuous_id)
    have hxU : x ∈ U := by
      change x - x ∈ Jf
      rw [sub_self]
      exact Jf.zero_mem
    obtain ⟨y, hyU, hy⟩ := (mem_closure_iff_nhds.mp hx) U (ho.mem_nhds hxU)
    exact AddSubgroup.mem_sup.mpr ⟨y, hy, x - y, hyU, by abel⟩
  change Jf.relIndex Kf = J.toAddSubgroup.relIndex K.toAddSubgroup
  rw [← hJ, AddSubgroup.relIndex_comap, ← hKs, AddSubgroup.relIndex_sup_right]

/-- The absolute Gram determinant of the pairing in an integral lattice basis. -/
def adelicGramWeight (D : LinearMap.BilinForm ℚ V)
    {L : Submodule ℤ V} [Submodule.IsLattice ℚ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) : ℝ≥0∞ :=
  ENNReal.ofReal |((D.toMatrix (b.extendOfIsLattice ℚ)).det : ℝ)|

omit [Module.Finite ℚ V] in
private theorem adelicGramWeight_eq_of_le (D : LinearMap.BilinForm ℚ V)
    {J K : Submodule ℤ V} [Submodule.IsLattice ℚ J] [Submodule.IsLattice ℚ K] (hJK : J ≤ K)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι ℤ J) (c : Basis κ ℤ K) :
    adelicGramWeight D b =
      (J.toAddSubgroup.relIndex K.toAddSubgroup : ℝ≥0∞) ^ 2 * adelicGramWeight D c := by
  let bQ := b.extendOfIsLattice ℚ
  let cQ := c.extendOfIsLattice ℚ
  let q := Fintype.equivOfCardEq
    ((finrank_eq_card_basis bQ).symm.trans (finrank_eq_card_basis cQ))
  let c' := cQ.reindex q.symm
  have hc' : (D.toMatrix c').det = (D.toMatrix cQ).det := by
    rw [← Matrix.det_submatrix_equiv_self q]
    congr 1
    ext i j
    simp [c']
  have hspanb : J.toAddSubgroup = AddSubgroup.closure (range bQ) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, span_extendOfIsLattice]
  have hspanc : K.toAddSubgroup = AddSubgroup.closure (range c') := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, Basis.range_reindex, span_extendOfIsLattice]
  have hi := AddSubgroup.relIndex_eq_abs_det J.toAddSubgroup K.toAddSubgroup hJK bQ c' hspanb hspanc
  have hdet : |(D.toMatrix bQ).det| =
      (J.toAddSubgroup.relIndex K.toAddSubgroup : ℚ) ^ 2 * |(D.toMatrix cQ).det| := by
    rw [hi, Basis.det_apply, ← hc', ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c' bQ D,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, pow_two]
    ac_rfl
  have hweight := congrArg (fun a : ℚ => ENNReal.ofReal (a : ℝ)) hdet
  simpa only [adelicGramWeight, Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using hweight

set_option backward.isDefEq.respectTransparency false in
private theorem measure_completedIntegralLattice_sq_mul_gramWeight_eq_of_le
    (μ : Measure Vf) [μ.IsAddLeftInvariant] (D : LinearMap.BilinForm ℚ V)
    {L M : Submodule ℤ V} [Submodule.IsLattice ℚ L] [Submodule.IsLattice ℚ M]
    (h : L ≤ M) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (u : Basis ι ℤ L) (v : Basis κ ℤ M) :
    μ (completedIntegralLattice L) ^ 2 * adelicGramWeight D u =
      μ (completedIntegralLattice M) ^ 2 * adelicGramWeight D v := by
  let Lf := completedIntegralLattice L
  let Mf := completedIntegralLattice M
  have hLfMf : Lf ≤ Mf := AddSubgroup.topologicalClosure_mono (AddSubgroup.map_mono h)
  obtain ⟨_, hLo⟩ := isCompact_isOpen_completedIntegralLattice L
  obtain ⟨hMc, hMo⟩ := isCompact_isOpen_completedIntegralLattice M
  let : Lf.IsFiniteRelIndex Mf :=
    Shimura.AlgebraInvolution.addIsFiniteRelIndex_of_isOpen_isCompact Lf Mf hLo hMc
  have hv : (Lf.relIndex Mf : ℝ≥0∞) * μ Lf = μ Mf :=
    Shimura.AlgebraInvolution.addRelIndex_mul_measure_of_le Lf Mf hLfMf
      hLo.measurableSet hMo.measurableSet μ
  have hv' : (L.toAddSubgroup.relIndex M.toAddSubgroup : ℝ≥0∞) *
      μ (completedIntegralLattice L) = μ (completedIntegralLattice M) := by
    rwa [relIndex_completedIntegralLattice h] at hv
  rw [adelicGramWeight_eq_of_le D h u v, ← hv', mul_pow]
  ac_rfl

/-- The squared additive Haar volume times the absolute Gram determinant is independent
of the full integral lattice and its basis. -/
theorem measure_completedIntegralLattice_sq_mul_gramWeight_eq
    (μ : Measure Vf) [μ.IsAddLeftInvariant] (D : LinearMap.BilinForm ℚ V)
    (J K : Submodule ℤ V) [Submodule.IsLattice ℚ J] [Submodule.IsLattice ℚ K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι ℤ J) (c : Basis κ ℤ K) :
    μ (completedIntegralLattice J) ^ 2 * adelicGramWeight D b =
      μ (completedIntegralLattice K) ^ 2 * adelicGramWeight D c := by
  classical
  let d := finBasis ℤ (J ⊔ K : Submodule ℤ V)
  have hJ : J ≤ J ⊔ K := le_sup_left
  have hK : K ≤ J ⊔ K := le_sup_right
  exact (measure_completedIntegralLattice_sq_mul_gramWeight_eq_of_le μ D hJ b d).trans
    (measure_completedIntegralLattice_sq_mul_gramWeight_eq_of_le μ D hK c d).symm

/-- A nondegenerate rational pairing determines an additive Haar normalization in which
the squared volume of each completed full lattice times its absolute Gram determinant is one. -/
theorem exists_addHaar_completedIntegralLattice_sq_mul_gramWeight_eq_one
    (D : LinearMap.BilinForm ℚ V) (hD : D.Nondegenerate)
    (J : Submodule ℤ V) [Submodule.IsLattice ℚ J] :
    ∃ μ : Measure Vf, μ.IsAddHaarMeasure ∧
      ∀ (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
        (b : Basis (Fin (finrank ℤ L)) ℤ L),
        μ (completedIntegralLattice L) ^ 2 * adelicGramWeight D b = 1 := by
  let c := finBasis ℤ J
  obtain ⟨hJc, hJo⟩ := isCompact_isOpen_completedIntegralLattice J
  let K : TopologicalSpace.PositiveCompacts Vf :=
    ⟨⟨completedIntegralLattice J, hJc⟩, by
      rw [hJo.interior_eq]
      exact ⟨0, (completedIntegralLattice J).zero_mem⟩⟩
  let a := Real.sqrt |((D.toMatrix (c.extendOfIsLattice ℚ)).det : ℝ)|
  have ha : 0 < a := Real.sqrt_pos_of_pos (abs_pos.mpr (by
    exact_mod_cast ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (c.extendOfIsLattice ℚ)).mp hD)))
  let μ : Measure Vf := (ENNReal.ofReal a)⁻¹ • addHaarMeasure K
  have h0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have htop : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
  let : μ.IsAddHaarMeasure :=
    IsAddHaarMeasure.smul (addHaarMeasure K) (by simp [htop]) (by simp [h0])
  have hμ : μ (completedIntegralLattice J) = (ENNReal.ofReal a)⁻¹ := by
    change (_ • addHaarMeasure K) (K : Set Vf) = _
    rw [Measure.smul_apply, smul_eq_mul, addHaarMeasure_self, mul_one]
  have hsq : ENNReal.ofReal a ^ 2 = adelicGramWeight D c := by
    rw [← ENNReal.ofReal_pow ha.le, Real.sq_sqrt (abs_nonneg _)]
    rfl
  refine ⟨μ, inferInstance, fun L _ b => ?_⟩
  rw [measure_completedIntegralLattice_sq_mul_gramWeight_eq μ D L J b c,
    hμ, ← hsq, ← mul_pow, ENNReal.inv_mul_cancel h0 htop, one_pow]

end Langlands.Global.RationalLattice
