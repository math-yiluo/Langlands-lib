import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting
import Langlands.Covering.KazhdanPatterson.KPAdelicTailIntegralProduct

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
private local instance (v : V) : SecondCountableTopology (F v) :=
  (isEmbedding_kpAdeleSingle v).secondCountableTopology
private local instance (v : V) : T2Space (F v) := (isEmbedding_kpAdeleSingle v).t2Space
private local instance (v : V) : LocallyCompactSpace (F v) := by
  cases v with
  | inl v =>
    exact (isCompact_kpNumberFieldIntegralRings_inl v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_kpNumberFieldIntegralRings (.inl v)).mem_nhds (O (.inl v)).zero_mem)
  | inr w => exact inferInstanceAs (LocallyCompactSpace w.Completion)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace (F v) := borel _
private local instance (v : V) : BorelSpace (F v) := ⟨rfl⟩

variable (m : Measure (Adeles K)) [m.IsAddHaarMeasure]
  (μ : ∀ v : KTheory.NumberFieldPlace K, @Measure (KTheory.placeCompletion K v) (borel _)) [hμ : ∀ v, letI : MeasurableSpace (KTheory.placeCompletion K v) := borel _; (μ v).IsAddHaarMeasure]

theorem swap (v : V) (G : Adeles K → ℂ)
    (hG : ∀ Y b, G (Y + kpAdeleSingle v b) = G Y)
    (h r : F v → ℂ) :
    (∫ Y, G Y * h (kpAdeleEval v Y) ∂m) * (∫ b, r b ∂μ v) =
      (∫ Y, G Y * r (kpAdeleEval v Y) ∂m) * ∫ b, h b ∂μ v := by
  have : (μ v).IsAddHaarMeasure := hμ v
  have : MeasurableAdd (F v) := ContinuousAdd.measurableAdd
  let A := kpAdeleAway (K := K) v
  have : LocallyCompactSpace A := (isClosed_kpAdeleAway v).locallyCompactSpace
  have : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (A : Set (Adeles K)))
  have : BorelSpace A := Subtype.borelSpace _
  have : BorelSpace (A × F v) := Prod.borelSpace
  let Θ : Adeles K ≃ₜ+ A × F v := {
    toFun := fun Y => (⟨Y - kpAdeleSingle v (kpAdeleEval v Y), sub_kpAdeleSingle_mem_kpAdeleAway v Y⟩,
      kpAdeleEval v Y)
    invFun := fun z => z.1.val + kpAdeleSingle v z.2
    left_inv := fun _ => sub_add_cancel _ _
    right_inv := by
      intro z
      have he : kpAdeleEval v (z.1.val + kpAdeleSingle v z.2) = z.2 := by
        rw [map_add, (mem_kpAdeleAway_iff v _).mp z.1.2, kpAdeleEval_kpAdeleSingle_self, zero_add]
      exact Prod.ext (Subtype.ext (by dsimp; rw [he, add_sub_cancel_right])) he
    map_add' := fun x y => Prod.ext (Subtype.ext (by dsimp; rw [map_add, map_add]; abel)) (map_add _ _ _)
    continuous_toFun := (continuous_id.sub ((continuous_kpAdeleSingle v).comp
      (continuous_kpAdeleEval v))).subtype_mk _ |>.prodMk (continuous_kpAdeleEval v)
    continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
      ((continuous_kpAdeleSingle v).comp continuous_snd) }
  have : MeasurableAdd A := ContinuousAdd.measurableAdd
  let ν : Measure A := Measure.addHaar
  have : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  have : (ν.prod (μ v)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ν (μ v)
  let c := Measure.addHaarScalarFactor (m.map Θ) (ν.prod (μ v))
  have hmap : m.map Θ = c • ν.prod (μ v) := Measure.isAddLeftInvariant_eq_smul _ _
  let e := Θ.toHomeomorph.toMeasurableEquiv
  have split (φ : F v → ℂ) :
      ∫ Y, G Y * φ (kpAdeleEval v Y) ∂m =
        c.toReal • ((∫ a : A, G a.val ∂ν) * ∫ b, φ b ∂μ v) := by
    rw [show (fun Y => G Y * φ (kpAdeleEval v Y)) =
      fun Y => (fun z : A × F v => G z.1.val * φ z.2) (e Y) by
        funext Y
        change _ = G (Y - kpAdeleSingle v (kpAdeleEval v Y)) * φ (kpAdeleEval v Y)
        rw [← hG (Y - _) (kpAdeleEval v Y), sub_add_cancel],
      ← integral_map_equiv e (fun z : A × F v => G z.1.val * φ z.2)]
    change ∫ z : A × F v, G z.1.val * φ z.2 ∂(m.map Θ) = _
    rw [hmap, integral_smul_nnreal_measure, integral_prod_mul (fun a : A => G a.val) φ, NNReal.smul_def]
  rw [split, split, Complex.real_smul, Complex.real_smul]
  ring

def box (B : ∀ v : V, Set (F v)) (S : Finset V) : Set (Adeles K) :=
  {Y | ∀ v ∉ S, kpAdeleEval v Y ∈ B v}

theorem exists_box : ∃ B : ∀ v : V, Set (F v),
    (∀ v : FinitePlace K, B (.inl v) = (O (.inl v) : Set _)) ∧
    (∀ v, IsCompact (B v) ∧ B v ∈ 𝓝 0) ∧ IsCompact (box B ∅) ∧ box B ∅ ∈ 𝓝 0 := by
  classical
  have hex (v : V) : ∃ C : Set (F v), IsCompact C ∧ C ∈ 𝓝 0 ∧ C ⊆ O v ∧
      (∀ w : FinitePlace K, v = .inl w → C = (O v : Set _)) := by
    cases v with
    | inl v => exact ⟨_, isCompact_kpNumberFieldIntegralRings_inl v,
        (isOpen_kpNumberFieldIntegralRings _).mem_nhds (O _).zero_mem, Set.Subset.rfl, fun _ _ => rfl⟩
    | inr w =>
      obtain ⟨C, hC, h0, hsub⟩ := exists_compact_subset (isOpen_kpNumberFieldIntegralRings (.inr w))
        (O (.inr w)).zero_mem
      exact ⟨C, hC, mem_interior_iff_mem_nhds.mp h0, hsub, fun _ h => by cases h⟩
  choose B hC h0 hsub hB using hex
  refine ⟨B, fun v => hB _ v rfl, fun v => ⟨hC v, h0 v⟩, ?_⟩
  let C := fun v : V => (Subtype.val : (O v : Set _) → F v) ⁻¹' B v
  let j := (kpNumberFieldAdeleHomeomorph (K := K)) ∘ RestrictedProduct.structureMap F
    (fun v => (O v : Set (F v))) cofinite
  have hj : _root_.Topology.IsOpenEmbedding j := kpNumberFieldAdeleHomeomorph.isOpenEmbedding.comp
    (RestrictedProduct.isOpenEmbedding_structureMap isOpen_kpNumberFieldIntegralRings)
  have heq : box B ∅ = j '' Set.univ.pi C := by
    ext Y
    constructor
    · intro hy
      have hy' (v : V) := hy v (Finset.notMem_empty _)
      refine ⟨fun v => ⟨kpAdeleEval v Y, hsub v (hy' v)⟩, Set.mem_univ_pi.mpr hy', ?_⟩
      exact kpNumberFieldAdeleHomeomorph.apply_symm_apply Y
    · rintro ⟨a, ha, rfl⟩ v _
      change (kpNumberFieldAdeleHomeomorph.symm (kpNumberFieldAdeleHomeomorph _)) v ∈ _
      rw [Homeomorph.symm_apply_apply]
      exact Set.mem_univ_pi.mp ha v
  rw [heq]
  constructor
  · apply IsCompact.image _ hj.continuous
    exact isCompact_univ_pi fun v => _root_.Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff
      (by simpa using hsub v) |>.mpr (hC v)
  · have hj0 : j 0 = 0 := map_zero (kpNumberFieldAdeleEquiv (K := K))
    rw [← hj0, hj.image_mem_nhds]
    let T := Set.range (Sum.inr : NumberField.InfinitePlace K → V)
    have ht : T.Finite := Set.finite_range _
    refine mem_of_superset ((isOpen_set_pi (s := fun v => interior (C v)) ht
      (fun _ _ => isOpen_interior)).mem_nhds ?_) ?_
    · exact fun v _ => mem_interior_iff_mem_nhds.mpr (continuous_subtype_val.continuousAt (h0 v))
    · intro a ha v _
      cases v with
      | inl v =>
        change (a (.inl v)).val ∈ B (.inl v)
        rw [hB _ v rfl]
        exact (a (.inl v)).property
      | inr w => exact interior_subset (ha _ ⟨w, rfl⟩)

def part (B : ∀ v : V, Set (F v)) (S : Finset V) (h : ∀ v : V, F v → ℂ) : Adeles K → ℂ :=
  (box B S).indicator (fun Y => ∏ v ∈ S, h v (kpAdeleEval v Y))

theorem integral_part (B : ∀ v : V, Set (F v)) (hB : ∀ v, IsCompact (B v))
    (h : ∀ v : V, F v → ℂ) (S : Finset V) :
    (∫ Y, part B S h Y ∂m) * (∏ v ∈ S, ((μ v).real (B v) : ℂ)) =
      (m.real (box B ∅) : ℂ) * ∏ v ∈ S, ∫ b, h v b ∂μ v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hm : MeasurableSet (box B ∅) := by
      simp only [box, Finset.notMem_empty, not_false_eq_true, forall_const, Set.ofPred_forall]
      have : Countable V := by
        have := finitePlace_countable K
        exact inferInstanceAs (Countable (FinitePlace K ⊕ NumberField.InfinitePlace K))
      exact MeasurableSet.iInter fun v => (continuous_kpAdeleEval v).measurable (hB v).measurableSet
    simp [part, integral_indicator hm, Complex.real_smul]
  | @insert v S hv ih =>
    let G := (box B (insert v S)).indicator (fun Y => ∏ w ∈ S, h w (kpAdeleEval w Y))
    have hinv (Y : Adeles K) (b : F v) : G (Y + kpAdeleSingle v b) = G Y := by
      have he (w : V) (hw : w ≠ v) : kpAdeleEval w (Y + kpAdeleSingle v b) = kpAdeleEval w Y := by
        rw [map_add, kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hw, add_zero]
      have hmem : Y + kpAdeleSingle v b ∈ box B (insert v S) ↔ Y ∈ box B (insert v S) := by
        refine forall_congr' fun w => forall_congr' fun hw => ?_
        rw [he w (fun e => hw (Finset.mem_insert.mpr (.inl e)))]
      simp only [G, Set.indicator, hmem]
      rw [Finset.prod_congr (s₁ := S) (s₂ := S) rfl (fun w hw => congrArg (h w) (he w
        (ne_of_mem_of_not_mem hw hv)))]
    let r := (B v).indicator (fun _ => (1 : ℂ))
    have hr : ∫ b, r b ∂μ v = ((μ v).real (B v) : ℂ) := by
      rw [show r = _ from rfl, integral_indicator (hB v).measurableSet, setIntegral_const,
        Complex.real_smul, mul_one]
    have h1 : part B (insert v S) h = fun Y => G Y * h v (kpAdeleEval v Y) := by
      funext Y
      simp only [part, G, Set.indicator, Finset.prod_insert hv]
      split <;> simp [mul_comm]
    have h2 : part B S h = fun Y => G Y * r (kpAdeleEval v Y) := by
      funext Y
      have he : Y ∈ box B S ↔ Y ∈ box B (insert v S) ∧ kpAdeleEval v Y ∈ B v := by
        exact ⟨fun h => ⟨fun w hw => h w (fun e => hw (Finset.mem_insert_of_mem e)), h v hv⟩,
          fun h w hw => if e : w = v then e.symm ▸ h.2 else h.1 w (by simp [e, hw])⟩
      simp only [part, G, r, Set.indicator, he]
      split_ifs <;> simp_all only [mul_zero, mul_one] <;> tauto
    have hswap := swap m μ v G hinv (h v) r
    rw [← h1, ← h2, hr] at hswap
    rw [Finset.prod_insert hv, Finset.prod_insert hv, ← mul_assoc, hswap, mul_right_comm, ih]
    ring

def tensor (h : ∀ v : V, F v → ℂ) (Y : Adeles K) : ℂ :=
  ∏ᶠ v, h v (kpAdeleEval v Y)

def Standard (h : ∀ v : V, F v → ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∀ b ∈ O v, h v b = 1

omit [m.IsAddHaarMeasure] in
theorem tendsto_part (B : ∀ v : V, Set (F v))
    (hO : ∀ v : FinitePlace K, B (.inl v) = (O (.inl v) : Set _))
    (h : ∀ v : V, F v → ℂ) (hs : Standard h)
    (hi : Integrable (tensor h) m) :
    Tendsto (fun A : Finset (FinitePlace K) => ∫ Y, part B (A.disjSum Finset.univ) h Y ∂m)
      atTop (𝓝 (∫ Y, tensor h Y ∂m)) := by
  classical
  let S := fun A : Finset (FinitePlace K) => A.disjSum (Finset.univ : Finset (NumberField.InfinitePlace K))
  have he (A) (Y) : Y ∈ box B (S A) ↔ ∀ v ∉ A, kpAdeleEval (.inl v) Y ∈ O (.inl v) := by
    constructor
    · intro hy v hv
      have hmem := hy (.inl v) (by simpa [S])
      rw [hO] at hmem
      exact hmem
    · intro hy v hv
      cases v with
      | inl v => rw [hO]; exact hy v (by simpa [S] using hv)
      | inr w => simp [S] at hv
  have hm (A) : MeasurableSet (box B (S A)) := by
    have := finitePlace_countable K
    rw [show box B (S A) = {Y | ∀ v ∉ A, kpAdeleEval (.inl v) Y ∈ O (.inl v)} from Set.ext (he A)]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      (continuous_kpAdeleEval _).measurable (isOpen_kpNumberFieldIntegralRings _).measurableSet
  have hmono : Monotone fun A => box B (S A) := by
    intro A C hac Y hy
    exact (he C Y).mpr fun v hv => (he A Y).mp hy v (fun e => hv (hac e))
  have ht : Tendsto (Sum.inl : FinitePlace K → V) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  have hun : (⋃ A, box B (S A)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro Y
    have hf := eventually_cofinite.mp (ht.eventually (kpNumberFieldAdeleHomeomorph.symm Y).eventually)
    refine Set.mem_iUnion.mpr ⟨hf.toFinset, (he _ _).mpr fun v hv => ?_⟩
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)
  have := finitePlace_countable K
  have hlim := tendsto_setIntegral_of_monotone hm hmono hi.integrableOn
  rw [hun, Measure.restrict_univ] at hlim
  apply hlim.congr'
  have hf := eventually_cofinite.mp (ht.eventually hs)
  filter_upwards [eventually_ge_atTop hf.toFinset] with A ha
  rw [← integral_indicator (hm A)]
  congr 1
  funext Y
  by_cases hy : Y ∈ box B (S A)
  · rw [Set.indicator_of_mem hy, part, Set.indicator_of_mem hy]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hn
    cases v with
    | inr w => simp at hn
    | inl v =>
      have hn' : v ∉ A := by simpa [S] using hn
      have hx : ∀ b ∈ O (.inl v), h (.inl v) b = 1 := by
        by_contra hc
        exact hn' (ha (hf.mem_toFinset.mpr hc))
      exact hv (hx _ ((he A Y).mp hy v hn'))
  · exact (Set.indicator_of_notMem hy _).trans (Set.indicator_of_notMem hy _).symm

def localIntegral (h : ∀ v : V, F v → ℂ) (v : V) := ∫ b, h v b ∂μ v

def arch (a : V → ℂ) := ∏ w : NumberField.InfinitePlace K, a (.inr w)

def LimitFormula (c : ℂ) : Prop :=
  ∀ h : ∀ v : V, F v → ℂ, Standard h → Integrable (tensor h) m →
    Tendsto (fun A : Finset (FinitePlace K) => c * arch (localIntegral μ h) *
      ∏ v ∈ A, localIntegral μ h (.inl v)) atTop (𝓝 (∫ Y, tensor h Y ∂m))

theorem exists_tendsto (hn : ∀ᶠ v : FinitePlace K in cofinite,
    μ (.inl v) (O (.inl v) : Set (F (.inl v))) = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ LimitFormula m μ c := by
  classical
  obtain ⟨B,hO,hB,hC,h0⟩ := exists_box (K := K)
  let a := fun v : V => ((μ v).real (B v) : ℂ)
  have ha (v) : a v ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    ((μ v).measure_pos_of_mem_nhds (hB v).2).ne' ((hB v).1.measure_lt_top).ne).ne'
  let d := (∏ᶠ v : FinitePlace K, a (.inl v)) * arch a
  have hd : d ≠ 0 := mul_ne_zero (finprod_ne_zero fun _ => ha _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ => ha _)
  have hm : (m.real (box B ∅) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (m.measure_pos_of_mem_nhds h0).ne' hC.measure_lt_top.ne).ne'
  refine ⟨_ / d, div_ne_zero hm hd, ?_⟩
  intro h hs hi
  apply (tendsto_part m B hO h hs hi).congr'
  have hf := eventually_cofinite.mp hn
  filter_upwards [eventually_ge_atTop hf.toFinset] with A hA
  have hprod : ∏ᶠ v : FinitePlace K, a (.inl v) = ∏ v ∈ A, a (.inl v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    apply hA
    apply hf.mem_toFinset.mpr
    intro he
    exact hv (by simp [a, Measure.real, hO, he])
  have hi' := integral_part m μ B (fun v => (hB v).1) h (A.disjSum Finset.univ)
  rw [Finset.prod_disjSum, Finset.prod_disjSum] at hi'
  apply mul_right_cancel₀ hd
  rw [show (∫ Y, part B (A.disjSum Finset.univ) h Y ∂m) * d = _ from
    (by unfold d; rw [hprod]; exact hi' : _ = (m.real (box B ∅) : ℂ) *
      ((∏ v ∈ A, localIntegral μ h (.inl v)) * arch (localIntegral μ h)))]
  field_simp

end Langlands.KazhdanPatterson.RankTwoProduct
