import Langlands.Covering.KazhdanPatterson.KPRankTwoProductHaar

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoProduct

open MeasureTheory Filter Langlands.Global KTheory
open scoped _root_.Topology ENNReal
universe u
variable {K : Type u} [Field K] [NumberField K]
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace (F v) := borel _
private local instance (v : V) : BorelSpace (F v) := ⟨rfl⟩

variable (m : Measure (Adeles K)) [m.IsAddHaarMeasure]
  (μ : ∀ v : KTheory.NumberFieldPlace K, @Measure (KTheory.placeCompletion K v) (borel _))
variable {h : ∀ v : KTheory.NumberFieldPlace K, KTheory.placeCompletion K v → ℂ}

theorem Standard.finite (hs : Standard h) (Y : Adeles K) :
    Function.HasFiniteMulSupport (fun v => h v (kpAdeleEval v Y)) := by
  apply eventually_cofinite.mp
  filter_upwards [hs, (kpNumberFieldAdeleHomeomorph.symm Y).eventually] with v hv hy
  exact hv _ hy

theorem continuous_factor (hs : Standard h) (hc : Continuous (tensor h))
    (hz : ∀ v, h v 0 ≠ 0) (v : V) : Continuous (h v) := by
  classical
  have hz' : tensor h 0 ≠ 0 := finprod_ne_zero fun i => by simpa using hz i
  have he : h v = fun b => tensor h (kpAdeleSingle v b) * h v 0 / tensor h 0 := by
    funext b
    let r : V → ℂ := fun i => if i = v then h v b / h v 0 else 1
    have hr : Function.HasFiniteMulSupport r := (Set.finite_singleton v).subset fun i hi => by
      by_contra hn
      exact hi (ite_eq_right hn)
    have he (i : V) : h i (kpAdeleEval i (kpAdeleSingle v b)) = h i (kpAdeleEval i 0) * r i := by
      by_cases hi : i = v
      · subst i
        simp [r, kpAdeleEval_kpAdeleSingle_self]
        field_simp [hz v]
      · rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hi, map_zero, show r i = 1 from ite_eq_right hi,
          mul_one]
    have hr' : ∏ᶠ i, r i = h v b / h v 0 := by
      rw [finprod_eq_single r v (fun _ hn => ite_eq_right hn)]
      simp [r]
    have ht : tensor h (kpAdeleSingle v b) = tensor h 0 * (h v b / h v 0) := by
      unfold tensor
      simp_rw [he]
      rw [finprod_mul_distrib (hs.finite 0) hr, hr']
    rw [ht]
    field_simp [hz v]
  rw [he]
  exact ((hc.comp (continuous_kpAdeleSingle v)).mul continuous_const).div_const _

def absFactors (h : ∀ v : V, F v → ℂ) (v : V) (b : F v) : ℂ := ‖h v b‖

theorem Standard.absFactors (hs : Standard h) : Standard (absFactors h) := by
  filter_upwards [hs] with v hv b hb
  simp [RankTwoProduct.absFactors, hv b hb]

theorem tensor_absFactors (hs : Standard h) : tensor (absFactors h) = fun Y => (‖tensor h Y‖ : ℂ) := by
  funext Y
  let n : ℂ →* ℂ := { toFun := fun z => ‖z‖
                      map_one' := by simp
                      map_mul' := by simp }
  exact (n.map_finprod (hs.finite Y)).symm

def phase (z : ℂ) := if z = 0 then (1 : ℂ) else (‖z‖ : ℂ) / z

theorem phase_mul (z : ℂ) : z * phase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [phase, hz]
  field_simp

theorem norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [phase, hz]

open Classical in
def modify (h : ∀ v : V, F v → ℂ) (D : Finset V) (v : V) : F v → ℂ :=
  if v ∈ D then absFactors h v else h v

theorem Standard.modify (hs : Standard h) (D : Finset V) : Standard (modify h D) := by
  classical
  filter_upwards [hs, hs.absFactors] with v hv ha
  unfold RankTwoProduct.modify
  split <;> assumption

omit [m.IsAddHaarMeasure] in
theorem integrable_modify (hs : Standard h) (hi : Integrable (tensor h) m)
    (hc : Continuous (tensor h)) (hz : ∀ v, h v 0 ≠ 0) (D : Finset V) :
    Integrable (tensor (modify h D)) m := by
  classical
  let P := fun (Y : Adeles K) v => phase (h v (kpAdeleEval v Y))
  have he : tensor (modify h D) = fun Y => tensor h Y * ∏ v ∈ D, P Y v := by
    funext Y
    let r : V → ℂ := fun i => if i ∈ D then P Y i else 1
    have hr : Function.mulSupport r ⊆ D := fun i hi => by
      by_contra hn
      exact hi (ite_eq_right hn)
    have hr' : ∏ᶠ i, r i = ∏ i ∈ D, P Y i := by
      rw [finprod_eq_prod_of_mulSupport_subset _ hr]
      exact Finset.prod_congr rfl fun _ hi => ite_eq_left hi
    rw [← hr', tensor, tensor, ← finprod_mul_distrib (hs.finite Y) (D.finite_toSet.subset hr)]
    apply finprod_congr
    intro v
    by_cases hv : v ∈ D <;> simp [modify, hv, r, P, phase_mul, absFactors]
  have hm : Measurable phase := Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Complex.continuous_ofReal.measurable.comp measurable_norm).div measurable_id)
  rw [he]
  refine hi.norm.mono' (hc.measurable.mul (Finset.measurable_fun_prod _ fun v _ => hm.comp
    (((continuous_factor hs hc hz v).comp (continuous_kpAdeleEval v)).measurable))).aestronglyMeasurable ?_
  filter_upwards with Y
  simp [norm_prod, P, norm_phase]

theorem nonzero_abs_integrals {c : ℂ} (hl : LimitFormula m μ c)
    (hs : Standard h) (hi : Integrable (tensor h) m)
    (hc : Continuous (tensor h)) (hz : ∀ v, h v 0 ≠ 0) :
    ∀ v, localIntegral μ (absFactors h) v ≠ 0 := by
  have hz' : tensor h 0 ≠ 0 := finprod_ne_zero fun i => by simpa using hz i
  have hp := integral_pos_of_integrable_nonneg_nonzero hc.norm hi.norm
    (fun Y => norm_nonneg _) (norm_ne_zero_iff.mpr hz')
  have he := tensor_absFactors hs
  have ht := hl _ hs.absFactors (by rw [he]; exact hi.norm.ofReal)
  rw [he, integral_complex_ofReal] at ht
  intro v hv
  apply Complex.ofReal_ne_zero.mpr hp.ne'
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  cases v with
  | inl v =>
    filter_upwards [eventually_ge_atTop ({v} : Finset _)] with A ha
    rw [Finset.prod_eq_zero (ha (Finset.mem_singleton_self v)) hv, mul_zero]
  | inr w =>
    filter_upwards with A
    rw [arch, Finset.prod_eq_zero (Finset.mem_univ w) hv, mul_zero, zero_mul]

omit [m.IsAddHaarMeasure] in
theorem integral_eq {c : ℂ} (hl : LimitFormula m μ c)
    (hs : Standard h) (hi : Integrable (tensor h) m)
    (hp : Multipliable fun v : FinitePlace K => localIntegral μ h (.inl v)) :
    (∫ Y, tensor h Y ∂m) = c * (arch (localIntegral μ h) *
      ∏' v : FinitePlace K, localIntegral μ h (.inl v)) := by
  rw [← mul_assoc]
  exact tendsto_nhds_unique (hl h hs hi) (tendsto_const_nhds.mul hp.hasProd)

theorem multipliable {c : ℂ} (hc0 : c ≠ 0) (hl : LimitFormula m μ c)
    (g : ∀ v : V, F v → ℂ) (hs : Standard h) (hi : Integrable (tensor h) m)
    (hc : Continuous (tensor h)) (hz : ∀ v, h v 0 ≠ 0)
    (he : ∀ᶠ v in cofinite, h v = g v) :
    Multipliable fun v : FinitePlace K => localIntegral μ g (.inl v) := by
  classical
  by_cases hg : ∃ v : FinitePlace K, localIntegral μ g (.inl v) = 0
  · exact (hasProd_zero_of_exists_eq_zero hg).multipliable
  push Not at hg
  let E := (eventually_cofinite.mp he).toFinset ∪ (Finset.univ.map
    (Function.Embedding.inr : NumberField.InfinitePlace K ↪ V))
  have hn := nonzero_abs_integrals m μ hl hs hi hc hz
  have heq (v) (hv : v ∈ E) : localIntegral μ (modify h E) v = localIntegral μ (absFactors h) v := by
    simp only [localIntegral, modify, ite_eq_left hv]
  have heq' (v) (hv : v ∉ E) : localIntegral μ (modify h E) v = localIntegral μ g v := by
    have hv' : h v = g v := by
      by_contra ht
      exact hv (Finset.mem_union_left _ ((eventually_cofinite.mp he).mem_toFinset.mpr ht))
    simp only [localIntegral, modify, ite_eq_right hv, hv']
  have ha : arch (localIntegral μ (modify h E)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    rw [heq _ (by simp [E])]
    exact hn _
  have ht := hl _ (hs.modify E) (integrable_modify m hs hi hc hz E)
  have hp : Multipliable fun v : FinitePlace K => localIntegral μ (modify h E) (.inl v) := by
    refine ⟨_, ((tendsto_const_nhds (x := (c * arch (localIntegral μ (modify h E)))⁻¹)).mul ht).congr' ?_⟩
    filter_upwards with A
    exact inv_mul_cancel_left₀ (mul_ne_zero hc0 ha) _
  apply hp.congr_cofinite₀
  · intro v
    by_cases hv : Sum.inl v ∈ E
    · rw [heq _ hv]; exact hn _
    · rw [heq' _ hv]; exact hg _
  · have ht' : Tendsto (Sum.inl : FinitePlace K → V) cofinite cofinite :=
      Sum.inl_injective.tendsto_cofinite
    have ho : ∀ᶠ v in cofinite, v ∉ E := by simp [eventually_cofinite]
    filter_upwards [ht'.eventually ho] with v hv
    exact heq' _ hv

end Langlands.KazhdanPatterson.RankTwoProduct
