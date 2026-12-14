import Langlands.Covering.KazhdanPatterson.KPMirabolicSquareBound

/-! # Square integrals over separated column fibers -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic
open AllField.Derivative.Mirabolic (latticeBox isCompact_latticeBox isOpen_latticeBox
  exists_latticeBox_subset)
open AllField.RankinSelberg.AdjacentDoubleIntegral (rowMeasure_map_mulVec columnHomeomorph)
open scoped _root_.Topology Matrix ENNReal NNReal

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

private theorem lintegral_le_of_coset_sums {X : Type} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (U : AddSubgroup X) (ho : IsOpen (U : Set X))
    (f : X → ℝ≥0∞) (hf : ∀ x u, u ∈ U → f (x+u) = f x)
    (B : ℝ≥0∞) (hb : ∀ s : Finset (X ⧸ U), ∑ i ∈ s, f i.out ≤ B) :
    ∫⁻ x, f x ∂μ ≤ B * μ U := by
  have : DiscreteTopology (X ⧸ U) := QuotientAddGroup.discreteTopology ho
  have : Countable (X ⧸ U) := countable_of_Lindelof_of_discrete
  let S (i : X ⧸ U) := (fun x => -i.out + x) ⁻¹' (U : Set X)
  have he : (⋃ i, S i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let i : X ⧸ U := x
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change -i.out + x ∈ U
    rw [add_comm, ← sub_eq_add_neg]
    exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq i).symm
  have hi (i : X ⧸ U) : ∫⁻ x in S i, f x ∂μ = f i.out * μ U := by
    have hs : MeasurableSet (S i) := (ho.preimage (continuous_const.add continuous_id)).measurableSet
    have heq : Set.EqOn f (fun _ => f i.out) (S i) := by
      intro x hx
      simpa using hf i.out (-i.out + x) hx
    rw [setLIntegral_congr_fun hs heq, setLIntegral_const]
    unfold S
    rw [measure_preimage_add]
  have ht := lintegral_iUnion_le (μ := μ) S f
  rw [he, Measure.restrict_univ] at ht
  refine ht.trans (ENNReal.summable.tsum_le_of_sum_le fun s => ?_)
  simp_rw [hi]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (hb s) _

variable (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
  (ν : AdditiveHaarMeasure F)

omit [IsTopologicalGroup E] in
private theorem column_lintegral_translate (g : E) (v : V) :
    (∫⁻ c, ‖ℓ (ρ (C.shift c) (ρ g v))‖ₑ ^ 2 ∂rowMeasure ν (m+1)) =
      C.size g • ∫⁻ c, ‖ℓ (ρ g (ρ (C.shift c) v))‖ₑ ^ 2 ∂rowMeasure ν (m+1) := by
  have := GeneralLocalField.secondCountableTopology F
  let f := fun c => ‖ℓ (ρ (C.shift c) (ρ g v))‖ₑ ^ 2
  have he := (columnHomeomorph F (C.linearPart g)).measurableEmbedding.lintegral_map
    (μ := rowMeasure ν (m+1)) f
  change (∫⁻ c, f c ∂(rowMeasure ν (m+1)).map (fun c => (C.linearPart g).val *ᵥ c)) =
    ∫⁻ c, ‖ℓ (ρ (C.shift ((C.linearPart g).val *ᵥ c)) (ρ g v))‖ₑ ^ 2 ∂rowMeasure ν (m+1) at he
  rw [rowMeasure_map_mulVec, lintegral_smul_measure] at he
  simp_rw [← C.shift_action] at he
  have hn : C.size g ≠ 0 := (map_ne_zero (LocalFieldData.ofInstances F).normalizedAbsHom).mpr
    (C.linearPart g).det_ne_zero
  change (C.size g)⁻¹ • _ = _ at he
  rw [← he, smul_inv_smul₀ hn]

/-- The sum of the column square integrals is bounded independently of the
number of samples when the linear parts are separated at fixed absolute determinant. -/
def KPColumnSquareIntegralStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
    (ν : AdditiveHaarMeasure F), IsSmooth ρ → HasSquareBound C ρ ℓ →
    ∀ (v : V) (N : Set (GeneralLinear (m+1) F)), N ∈ 𝓝 1 → ∀ t : ℝ≥0,
      ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (ι : Type) [Fintype ι] (g : ι → E),
        (∀ i, C.size (g i) = t) →
        (∀ i j, (C.linearPart (g i))⁻¹ * C.linearPart (g j) ∈ N → i = j) →
        ∑ i, (∫⁻ c, ‖ℓ (ρ (C.shift c) (ρ (g i) v))‖ₑ ^ 2 ∂rowMeasure ν (m+1)) ≤ B

set_option maxHeartbeats 800000 in
theorem kpColumnSquareIntegral : KPColumnSquareIntegralStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ ν hρ hs v N hN t
  have := GeneralLocalField.secondCountableTopology F
  let μ := rowMeasure ν (m+1)
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let T := LocalFieldData.ofInstances F
  obtain ⟨K,hK⟩ := hρ v
  have h0 : C.shift ⁻¹' (K : Set E) ∈ 𝓝 0 :=
    (K.isOpen.preimage C.continuous_shift).mem_nhds (by simp)
  obtain ⟨l,hl⟩ := exists_latticeBox_subset T h0
  let U := latticeBox T (m+1) l
  have ho : IsOpen (U : Set (Fin (m+1) → F)) := isOpen_latticeBox T _ _
  have hc : IsCompact (U : Set (Fin (m+1) → F)) := isCompact_latticeBox T _ _
  let W := (projection ⁻¹' N) ∩ (lastColumn ⁻¹' (U : Set (Fin (m+1) → F)))
  have hW : W ∈ 𝓝 1 := inter_mem
    ((continuous_projection.tendsto 1) (by rwa [map_one]))
    ((ho.preimage continuous_lastColumn).mem_nhds
      (by change lastColumn _ ∈ U; rw [lastColumn_one]; exact U.zero_mem))
  obtain ⟨B,hB,hb⟩ := hs v W hW t
  refine ⟨t • (B * μ U), ?_, fun ι _ g hg hsep => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top hB hc.measure_lt_top.ne)
  simp_rw [column_lintegral_translate, hg]
  rw [← Finset.smul_sum]
  refine mul_le_mul_right ?_ (t : ℝ≥0∞)
  let f (i : ι) := fun c => ‖ℓ (ρ (g i) (ρ (C.shift c) v))‖ₑ ^ 2
  have hf (i : ι) : Measurable (f i) :=
    (column_coefficient_locallyConstant C ρ (ℓ.comp (ρ (g i))) hρ v).continuous.measurable.enorm.pow_const 2
  rw [← lintegral_finsetSum _ (fun i _ => hf i)]
  refine lintegral_le_of_coset_sums μ U ho _ ?_ B ?_
  · intro x u hu
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [C.shift_add, map_mul, Module.End.mul_apply, show ρ (C.shift u) v = v from hK ⟨_,hl hu⟩]
  intro s
  let d (q : s) : Fin (m+1) → F := q.val.out
  let a (p : s × ι) := g p.2 * C.shift (d p.1)
  have ha (p : s × ι) : C.size (a p) = t := by simp [a, Cover.size_mul, hg]
  have he (p q : s × ι) (hpq : (C.proj (a p))⁻¹ * C.proj (a q) ∈ W) : p = q := by
    obtain ⟨p,i⟩ := p
    obtain ⟨q,j⟩ := q
    have he : i = j := by
      apply hsep
      change (projection (C.proj (g i)))⁻¹ * projection (C.proj (g j)) ∈ N
      have hx := hpq.1
      change projection _ ∈ N at hx
      simpa only [a, Cover.shift, map_mul, map_inv, C.proj_column, projection_radicalElement,
        mul_one] using hx
    subst j
    have hx := hpq.2
    change lastColumn _ ∈ U at hx
    simp only [a, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      C.lastColumn_shift_diff] at hx
    have heq : (d q : (Fin (m+1) → F) ⧸ U) = d p := QuotientAddGroup.eq_iff_sub_mem.mpr hx
    have h : p = q := Subtype.ext ((Quotient.out_eq p.val).symm.trans
      (heq.symm.trans (Quotient.out_eq q.val)))
    rw [h]
  have h := hb _ a ha he
  rw [Fintype.sum_prod_type] at h
  simp only [a, map_mul, Module.End.mul_apply, d] at h
  rw [← Finset.sum_attach]
  exact h

end Langlands.KazhdanPatterson.MirabolicRank
