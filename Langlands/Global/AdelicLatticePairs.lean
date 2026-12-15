import Langlands.Global.UniformLatticePairs
import Langlands.Global.HermitianFrameProduct

/-! # Reciprocal bounds for lattices with a finite component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Module Set Metric Topology
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (L : AddSubgroup (E × F)) (μ : Measure (E × F))

/-- A compact bound on finite components and reciprocal real bounds for a pair
of transformed lattice points, the second avoiding a specified half-dimensional subspace. -/
def HasSplitLatticePairs : Prop :=
  ∃ (C : Set F) (R : ℝ), IsCompact C ∧ 1 ≤ R ∧
    ∀ g : E × F →+ E × F, IsClosedEmbedding g → MeasurePreserving g μ μ →
    (∀ x : L, x ≠ 0 → (g x).1 ≠ 0) →
    ∀ K : L → Submodule ℝ E, (∀ x : L, x ≠ 0 → 2 * finrank ℝ (K x) = finrank ℝ E) →
    ∃ (s : ℝ) (x y : L), 1 ≤ s ∧ x ≠ 0 ∧ (g y).1 ∉ K x ∧ (g x).2 ∈ C ∧ (g y).2 ∈ C ∧
      s * ‖(g x).1‖ ≤ R ∧ ‖(g y).1‖ ≤ s * R

variable [μ.IsAddHaarMeasure] [Nontrivial E] [Countable L] {D : Set (E × F)}

private theorem compact_hits (fund : IsAddFundamentalDomain L D μ) (hf : μ D ≠ ⊤) :
    ∃ C : Set (E × F), IsCompact C ∧ ∀ g : E × F →+ E × F,
      MeasurePreserving g μ μ → ∃ x : L, x ≠ 0 ∧ g x ∈ C := by
  have htop : μ D < μ univ := by rw [measure_univ_of_isAddLeftInvariant]; exact lt_top_iff_ne_top.mpr hf
  have : Regular μ := by
    let K : TopologicalSpace.PositiveCompacts (E × F) := Classical.arbitrary _
    exact regular_of_isAddLeftInvariant K.isCompact K.interior_nonempty K.isCompact.measure_lt_top.ne
  obtain ⟨C,_,hC,hc⟩ := isOpen_univ.exists_lt_isCompact htop
  refine ⟨_,(hC.prod hC).image (continuous_fst.sub continuous_snd),?_⟩
  intro g hm
  have hlt : μ D < μ (g ⁻¹' C) := by
    rw [hm.measure_preimage hC.measurableSet.nullMeasurableSet]
    exact hc
  obtain ⟨x,y,hxy,hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund
    (hm.measurable hC.measurableSet).nullMeasurableSet hlt
  obtain ⟨_,⟨v,hv,rfl⟩,w,hw,hvw⟩ := Set.not_disjoint_iff.mp hnd
  refine ⟨x-y,sub_ne_zero.mpr hxy,?_⟩
  simp_rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm _ w, ← sub_eq_sub_iff_add_eq_add,
    ← AddSubgroup.coe_sub] at hvw
  rw [← hvw]
  exact ⟨(g w,g v),⟨hw,hv⟩,(map_sub g w v).symm⟩

omit [Nontrivial E] in
private theorem measurePreserving_real_det_one (f : E →ₗ[ℝ] E) (hf : f.det = 1) :
    MeasurePreserving (Prod.map f (id : F → F)) μ μ := by
  let dx : Measure E := addHaar
  obtain ⟨ν,hν,h⟩ := exists_addHaar_prod_right dx μ
  have hm : MeasurePreserving f dx dx := by
    have hc := f.continuous_of_finiteDimensional.measurable
    refine ⟨hc,?_⟩
    ext S hS
    rw [Measure.map_apply hc hS,addHaar_preimage_linearMap dx (hf.trans_ne one_ne_zero),
      hf, inv_one,abs_one, ENNReal.ofReal_one,one_mul]
  rw [← h]
  exact hm.prod (MeasurePreserving.id ν)

set_option maxHeartbeats 650000 in
/-- Choose a shortest vector subject to the compact restriction at the finite
component, then stretch its assigned subspace before applying Blichfeldt again. -/
theorem hasSplitLatticePairs [DiscreteTopology L] (fund : IsAddFundamentalDomain L D μ)
    (hf : μ D ≠ ⊤) : HasSplitLatticePairs L μ := by
  obtain ⟨C,hC,hits⟩ := compact_hits L μ fund hf
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let e : E ≃ₗ[ℝ] V := (toEuclidean (E := E)).toLinearEquiv
  let f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he := e.toContinuousLinearEquiv.continuous
  obtain ⟨r,hr⟩ := hC.exists_bound_of_continuousOn (he.comp continuous_fst).continuousOn
  let R := r + 1
  let B := Prod.snd '' C
  have hB : IsCompact B := hC.image continuous_snd
  have hbound (u : E × F) (hu : u ∈ C) : ‖e u.1‖ < R :=
    lt_of_le_of_lt (hr u hu) (lt_add_one _)
  refine ⟨B,max 1 (‖f‖ * R),hB,le_max_left _ _,?_⟩
  intro g hc hm hn K hK
  obtain ⟨z,hz,hzC⟩ := hits g hm
  let A := e ⁻¹' closedBall (0 : V) R
  have hA : IsCompact A := e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)
  have hL : IsClosed (L : Set (E × F)) := AddSubgroup.isClosed_of_discreteTopology
  have hgl : IsClosedEmbedding (fun u : L => g u) := hc.comp hL.isClosedEmbedding_subtypeVal
  let S := ((fun u : L => g u) ⁻¹' (A ×ˢ B)) ∩ {u : L | u ≠ 0}
  have hS : IsCompact S := (hgl.isCompact_preimage (hA.prod hB)).inter_right (isClosed_discrete _)
  have hzS : z ∈ S := ⟨⟨show e (g z).1 ∈ closedBall 0 R by simpa using (hbound _ hzC).le,
    ⟨_,hzC,rfl⟩⟩,hz⟩
  have hnorm : Continuous (fun u : L => ‖e (g u).1‖) :=
    (show Continuous (fun v : V => ‖v‖) from @continuous_norm V _).comp
      (show Continuous (fun u : L => e (g u).1) from he.comp (continuous_fst.comp hgl.continuous))
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn ⟨z,hzS⟩
    hnorm.continuousOn
  have hx' : 0 < ‖e (g x).1‖ := norm_pos_iff.mpr (e.map_ne_zero_iff.mpr (hn x hx.2))
  have hxr : ‖e (g x).1‖ ≤ R := (show ‖e (g x).1‖ ≤ ‖e (g z).1‖ from hmin hzS).trans
    (hbound _ hzC).le
  let s := R / ‖e (g x).1‖
  have hs : 1 ≤ s := (one_le_div hx').mpr hxr
  have hs' := zero_lt_one.trans_le hs
  have hsq : s * ‖e (g x).1‖ = R := div_mul_cancel₀ _ hx'.ne'
  let W := (K x).map e.toLinearMap
  have hd : 2 * finrank ℝ W = finrank ℝ V := by
    unfold W
    rw [e.finrank_map_eq,hK x hx.2]
    exact e.finrank_eq
  let T := e.symm.toLinearMap ∘ₗ balancedStretch W s ∘ₗ e.toLinearMap
  have hT : T.det = 1 := by
    change (e.symm.toLinearMap ∘ₗ balancedStretch W s ∘ₗ e.symm.symm.toLinearMap).det = 1
    rw [LinearMap.det_conj,det_balancedStretch hd hs']
  let G := (T.toAddMonoidHom.prodMap (AddMonoidHom.id F)).comp g
  obtain ⟨y,hy,hyC⟩ := hits G ((measurePreserving_real_det_one μ T hT).comp hm)
  have hyB : (g y).2 ∈ B := ⟨_,hyC,rfl⟩
  have hyR : ‖balancedStretch W s (e (g y).1)‖ < R := by
    have hy' := hbound _ hyC
    change ‖e (e.symm (balancedStretch W s (e (g y).1)))‖ < R at hy'
    rwa [e.apply_symm_apply] at hy'
  have hnrm (u : E) : ‖u‖ ≤ ‖f‖ * ‖e u‖ := by
    have hl := f.le_opNorm (e u)
    change ‖e.symm (e u)‖ ≤ _ at hl
    rwa [e.symm_apply_apply] at hl
  refine ⟨s,x,y,hs,hx.2,?_,hx.1.2,hyB,?_,?_⟩
  · intro hyK
    have hyW : e (g y).1 ∈ W := ⟨_,hyK,rfl⟩
    rw [balancedStretch_mem hyW,norm_smul,Real.norm_of_nonneg hs'.le] at hyR
    have hyr := (le_mul_of_one_le_left (norm_nonneg (e (g y).1)) hs).trans hyR.le
    have hyS : y ∈ S := ⟨⟨show e (g y).1 ∈ closedBall 0 R by simpa [dist_eq_norm] using hyr,hyB⟩,hy⟩
    have hxy : ‖e (g x).1‖ ≤ ‖e (g y).1‖ := hmin hyS
    exact hyR.not_ge (hsq.ge.trans (mul_le_mul_of_nonneg_left hxy hs'.le))
  · refine le_trans (mul_le_mul_of_nonneg_left (hnrm _) hs'.le) ?_
    rw [mul_left_comm,hsq]
    exact le_max_right _ _
  · have hy' := (norm_le_balancedStretch W _ hs).trans (mul_le_mul_of_nonneg_left hyR.le hs'.le)
    refine le_trans ((hnrm _).trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hs'.le

end Langlands.Global.WeilSiegel
