import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitMeasure

/-! # Projection of a quotient with a compact set of tail representatives -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory TraceFormula QuotientIntegration Topology
open scoped ENNReal

variable {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Group (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Subgroup G) (H : ∀ i, Subgroup (L i)) (E : ∀ i, G →ₜ* L i)
  (hE : ∀ a ∈ A, ∀ i, E i a ∈ H i)
  (s : (∀ i, L i) →ₜ* G) (B : Set G)

/-- The selected coordinates of a left coset. -/
def kpOrbitCoordinates (hE : ∀ a ∈ A, ∀ i, E i a ∈ H i) : LeftQuotient A → ∀ i, LeftQuotient (H i) :=
  descend A (fun x i => leftQuotientMap (H i) (E i x)) (by
    intro a x
    funext i
    symm
    apply (leftQuotient_mk_eq_mk_iff _ _ _).mpr
    rw [map_mul, mul_inv_cancel_right]
    exact hE _ a.property i)

/-- Cosets represented by arbitrary inserted coordinates times a tail in `B`. -/
def kpOrbitTail : Set (LeftQuotient A) :=
  {q | ∃ b ∈ B, ∃ g, leftQuotientMap A (s g * b) = q}

variable [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  [∀ i, MeasurableSpace (LeftQuotient (H i))] [∀ i, BorelSpace (LeftQuotient (H i))]
  [∀ i, LocallyCompactSpace (L i)] [∀ i, SecondCountableTopology (L i)]

/-- The restriction to a compact set of tail representatives is Borel. -/
theorem measurableSet_kpOrbitTail (hA : IsClosed (A : Set G)) (hB : IsCompact B) :
    MeasurableSet (kpOrbitTail A s B) := by
  let : T2Space (LeftQuotient A) := leftQuotient_t2Space A hA
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let f := fun z : (∀ i, L i) × B => leftQuotientMap A (s z.1 * z.2.val)
  have hf : Continuous f := (leftQuotient_isOpenQuotientMap A).continuous.comp
    ((s.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have he : kpOrbitTail A s B = Set.range f := by
    ext q
    constructor
    · rintro ⟨b, hb, g, rfl⟩
      exact ⟨(g, ⟨b, hb⟩), rfl⟩
    · rintro ⟨⟨g, b⟩, rfl⟩
      exact ⟨b, b.property, g, rfl⟩
  obtain ⟨K, hK, hKe⟩ := isSigmaCompact_range hf
  rw [he, ← hKe]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

include hE in
/-- Insertions may change each coordinate by a central element of its
stabilizer, as in normalization to determinant norm one. -/
theorem hasKPOrbitProjection_tail (hH : ∀ i, IsClosed (H i : Set (L i)))
    (hs : ∀ g, (∀ i, g i ∈ H i) → s g ∈ A)
    (hmem : ∀ g i, E i (s g) * (g i)⁻¹ ∈ H i)
    (hc : ∀ g i, ∀ y : L i, Commute (E i (s g) * (g i)⁻¹) y)
    (hB : IsCompact B) (hB₁ : ∀ b ∈ B, ∀ i, E i b ∈ H i)
    (hB₂ : ∀ b ∈ B, ∀ g, Commute (s g) b)
    (μ : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ g, MeasurePreserving (rightTranslate A g) μ μ) :
    HasKPOrbitProjection H (μ.restrict (kpOrbitTail A s B)) (kpOrbitCoordinates A H E hE) := by
  let p := kpOrbitCoordinates A H E hE
  let T := kpOrbitTail A s B
  have hpm : Measurable p := by
    apply Measurable.of_eval
    intro i
    apply Continuous.measurable
    apply (leftQuotient_isOpenQuotientMap A).isQuotientMap.continuous_iff.mpr
    exact (leftQuotient_isOpenQuotientMap (H i)).continuous.comp (E i).continuous
  have hpt (g : ∀ i, L i) (q : LeftQuotient A) (i : ι) :
      p (rightTranslate A (s g) q) i = rightTranslate (H i) (g i) (p q i) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change leftQuotientMap (H i) (E i (x * s g)) = leftQuotientMap (H i) (E i x * g i)
      symm
      apply (leftQuotient_mk_eq_mk_iff _ _ _).mpr
      rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (E i (s g)),
        ← mul_assoc, ← (hc g i (E i x)).eq, mul_inv_cancel_right]
      exact hmem g i
  have hT (g : ∀ i, L i) : (rightTranslate A (s g)) ⁻¹' T = T := by
    have hi (y : ∀ i, L i) (q : LeftQuotient A) (hq : q ∈ T) : rightTranslate A (s y) q ∈ T := by
      obtain ⟨b, hb, z, rfl⟩ := hq
      refine ⟨b, hb, z * y, ?_⟩
      change leftQuotientMap A _ = leftQuotientMap A (s z * b * s y)
      rw [map_mul, mul_assoc, (hB₂ b hb y).eq, mul_assoc]
    ext q
    refine ⟨fun h => ?_, hi g q⟩
    simpa [rightTranslate_mul] using hi g⁻¹ _ h
  refine ⟨hpm, ?_, fun g => ⟨rightTranslate A (s g), ?_, hpt g⟩⟩
  · intro K hK
    let : ∀ i, T2Space (LeftQuotient (H i)) := fun i => leftQuotient_t2Space _ (hH i)
    let : ∀ i, SecondCountableTopology (LeftQuotient (H i)) := fun i =>
      (leftQuotient_isOpenQuotientMap (H i)).secondCountableTopology
    choose C hC he using fun i => leftQuotient_exists_isCompact_image (H i) (hH i)
      (hK.image (continuous_apply i))
    let M := Set.pi Set.univ C
    have hM : IsCompact M := isCompact_univ_pi hC
    have hD := ((hM.image s.continuous).mul hB).image (leftQuotient_isOpenQuotientMap A).continuous
    rw [Measure.restrict_apply (hpm hK.measurableSet)]
    refine lt_of_le_of_lt (measure_mono ?_) hD.measure_lt_top
    rintro q ⟨hq, b, hb, g, rfl⟩
    have hpq (i : ι) : leftQuotientMap (H i) (g i) ∈ leftQuotientMap (H i) '' C i := by
      rw [he]
      refine ⟨_, hq, ?_⟩
      change p (leftQuotientMap A (s g * b)) i = _
      rw [(hB₂ b hb g).eq]
      change p (rightTranslate A (s g) (leftQuotientMap A b)) i = _
      rw [hpt]
      change leftQuotientMap (H i) (E i b * g i) = _
      symm
      apply (leftQuotient_mk_eq_mk_iff _ _ _).mpr
      rw [mul_inv_cancel_right]
      exact hB₁ b hb i
    choose y hy hy' using hpq
    refine ⟨s y * b, ⟨_, ⟨y, fun i _ => hy i, rfl⟩, _, hb, rfl⟩, ?_⟩
    apply (leftQuotient_mk_eq_mk_iff _ _ _).mpr
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← map_inv, ← map_mul]
    exact hs _ fun i => (leftQuotient_mk_eq_mk_iff _ _ _).mp (hy' i)
  · have h := (hμ (s g)).restrict_preimage_emb (rightTranslate A (s g)).measurableEmbedding T
    rwa [hT] at h

end Langlands.KazhdanPatterson
