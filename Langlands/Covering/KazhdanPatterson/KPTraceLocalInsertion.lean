import Langlands.Covering.KazhdanPatterson.KPTraceTameFixed

/-! # Local convolution through the two central integrations -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Set Filter
open scoped Pointwise

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [Group Y]
  (ν : Measure X) (j : X → Y) (b : X → ℂ)

/-- Average of left translates using a parametrized family of group elements. -/
def kpTraceInsert (k : Y → ℂ) (y : Y) : ℂ := ∫ x, b x * k ((j x)⁻¹ * y) ∂ν

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite ν]
  [IsFiniteMeasureOnCompacts ν] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {j : X → Y} {b : X → ℂ}

theorem kpTraceInsert.split {P M : Type*} [Group P] [TopologicalSpace P] [MeasurableSpace P]
    [T2Space P] [MeasurableMul P] [BorelSpace P] [Group M] [TopologicalSpace M]
    (e : Y ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] [SigmaFinite α]
    (c : ℂ) (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b)
    {k : Y → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    kpTraceNormalizedSplit e α c (kpTraceInsert ν j b k) =
      kpTraceInsert ν (fun x => (e (j x)).2) b (kpTraceNormalizedSplit e α c k) := by
  funext g
  let I (p : P) (x : X) := b x * (c⁻¹ * k ((j x)⁻¹ * e.symm (p,g)))
  have hc : Continuous (Function.uncurry I) := (hb.comp continuous_snd).mul (continuous_const.mul
    (hk.comp ((hj.comp continuous_snd).inv.mul (e.symm.continuous.comp
      (continuous_fst.prodMk continuous_const)))))
  have hs : HasCompactSupport (Function.uncurry I) := by
    apply HasCompactSupport.intro ((((hB.isCompact.image hj).mul hK.isCompact).image
      e.continuous.fst).prod hB.isCompact)
    rintro ⟨p,x⟩ h
    by_contra hn
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (show I p x ≠ 0 from hn)
    have hm := subset_tsupport k (right_ne_zero_of_mul hy)
    refine h ⟨⟨e.symm (p,g),⟨j x,⟨x,subset_tsupport _ hx,rfl⟩,_,hm,mul_inv_cancel_left _ _⟩,?_⟩,
      subset_tsupport _ hx⟩
    exact congrArg Prod.fst (e.apply_symm_apply (p,g))
  refine Eq.trans ?_ ((integral_integral_swap (μ := α) (ν := ν) (f := I)
    (hc.integrable_of_hasCompactSupport hs)).trans ?_)
  · unfold kpTraceNormalizedSplit kpTraceSplitAverage kpTraceInsert
    apply integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  · unfold kpTraceInsert
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he : (e (j x)).2⁻¹ = (e ((j x)⁻¹)).2 := by rw [map_inv]; rfl
    rw [he,kpTraceNormalizedSplit_translate]
    exact integral_const_mul _ _

theorem kpTraceInsert.cut [T2Space Y] [MeasurableSpace (Subgroup.center Y)]
    [BorelSpace (Subgroup.center Y)] (ρ : Measure (Subgroup.center Y)) [SigmaFinite ρ]
    [IsFiniteMeasureOnCompacts ρ] {ψ : Subgroup.center Y →* ℂˣ} (hψ : Continuous ψ)
    {w : Subgroup.center Y → ℂ} (hw : Continuous w) (hW : HasCompactSupport w)
    (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b)
    {k : Y → ℂ} (hk : Continuous k) :
    kpTraceCutoffAverage (Subgroup.center Y).subtype ψ ρ w (kpTraceInsert ν j b k) =
      kpTraceInsert ν j b (kpTraceCutoffAverage (Subgroup.center Y).subtype ψ ρ w k) := by
  funext g
  let I (z : Subgroup.center Y) (x : X) := w z * ((b x * k ((j x)⁻¹ * (z.val * g))) * (ψ z : ℂ))
  have hc : Continuous (Function.uncurry I) := (hw.comp continuous_fst).mul
    (((hb.comp continuous_snd).mul (hk.comp ((hj.comp continuous_snd).inv.mul
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))).mul
      (Units.continuous_val.comp (hψ.comp continuous_fst)))
  have hs : HasCompactSupport (Function.uncurry I) := by
    apply HasCompactSupport.intro (hW.isCompact.prod hB.isCompact)
    rintro ⟨z,x⟩ h
    by_contra hn
    obtain ⟨hz,hx⟩ := mul_ne_zero_iff.mp (show I z x ≠ 0 from hn)
    exact h ⟨subset_tsupport _ hz,subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hx))⟩
  refine Eq.trans ?_ ((integral_integral_swap (μ := ρ) (ν := ν) (f := I)
    (hc.integrable_of_hasCompactSupport hs)).trans ?_)
  · unfold kpTraceCutoffAverage kpTraceInsert
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    rw [← integral_mul_const,← integral_const_mul]
    rfl
  · unfold kpTraceInsert kpTraceCutoffAverage
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [I,Subgroup.subtype_apply]
    rw [← mul_assoc (j x)⁻¹ z.val,
      Subgroup.mem_center_iff.mp z.property (j x)⁻¹,mul_assoc z.val]
    ring

/-- The integrated action of an inserted function is left composition by
the local operator. Only continuity of the orbit at the given vector is used. -/
theorem kpTraceInsert.integral [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure Y) [μ.IsHaarMeasure] [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : Y →* E →L[ℂ] E) (v : E) (hv : Continuous fun y => π y v)
    (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b)
    {k : Y → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    (∫ y, kpTraceInsert ν j b k y • π y v ∂μ) =
      ∫ x, b x • π (j x) (∫ y, k y • π y v ∂μ) ∂ν := by
  let I (y : Y) (x : X) := (b x * k ((j x)⁻¹ * y)) • π y v
  have hi : Integrable (Function.uncurry I) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry I) := ((hb.comp continuous_snd).mul
      (hk.comp ((hj.comp continuous_snd).inv.mul continuous_fst))).smul (hv.comp continuous_fst)
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (((hB.isCompact.image hj).mul hK.isCompact).prod hB.isCompact)
    rintro ⟨y,x⟩ h
    by_contra hn
    have hn' : b x * k ((j x)⁻¹ * y) ≠ 0 := fun he => hn (by change I y x = 0; simp [I,he])
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn'
    exact h ⟨⟨j x,⟨x,subset_tsupport _ hx,rfl⟩,_,subset_tsupport _ hy,mul_inv_cancel_left _ _⟩,
      subset_tsupport _ hx⟩
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (integral_smul_const _ _).symm
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hi' : Integrable (fun y => k y • π y v) μ := (hk.smul hv).integrable_of_hasCompactSupport hK.smul_right
  rw [← integral_mul_left_eq_self (fun y => I y x) (j x),
    ← (π (j x)).integral_comp_comm hi',
    ← integral_smul]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [I, inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul, mul_smul]

end Langlands.KazhdanPatterson
