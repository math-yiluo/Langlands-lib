import Langlands.Covering.KazhdanPatterson.CoverOrbitalPushforward

/-! # Normalized compact factorization and the pushforward of Haar measures -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure BaseChange _root_.Topology Filter
open scoped ENNReal

universe u

attribute [local instance] subgroupSC

variable {E G : Type u} [Group E] [Group G] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

theorem normalized_factorization [MeasurableSpace E] [BorelSpace E] (P K : Subgroup E)
    [mP : MeasurableSpace P] [BorelSpace P] [mK : MeasurableSpace K] [BorelSpace K]
    (hp : IsClosed (P : Set E)) (hc : IsCompact (K : Set E)) (ho : IsOpen (K : Set E))
    (hi : ∀ x : E, ∃ p ∈ P, ∃ k ∈ K, x = p * k) :
    ∃ (μ : Measure E) (ν : Measure P) (κ : Measure K),
      μ.IsHaarMeasure ∧ ν.IsHaarMeasure ∧ κ.IsHaarMeasure ∧ IsProbabilityMeasure κ ∧
      μ K = 1 ∧ ν {p | (p : E) ∈ K} = 1 ∧
      μ = (ν.prod κ).map (fun z => (z.1 : E) * z.2) := by
  have heP : mP = Subtype.instMeasurableSpace := (BorelSpace.measurable_eq (α := P)).trans
    (@BorelSpace.measurable_eq P _ Subtype.instMeasurableSpace inferInstance).symm
  have heK : mK = Subtype.instMeasurableSpace := (BorelSpace.measurable_eq (α := K)).trans
    (@BorelSpace.measurable_eq K _ Subtype.instMeasurableSpace inferInstance).symm
  subst mP mK
  have : LocallyCompactSpace P := hp.locallyCompactSpace
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨μ,hμ,hμ1⟩ := exists_isHaarMeasure_eq_one hc (by rw [ho.interior_eq]; exact ⟨1,K.one_mem⟩)
  have hpc : IsCompact {p : P | (p : E) ∈ K} := hp.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hpo : IsOpen {p : P | (p : E) ∈ K} := ho.preimage continuous_subtype_val
  obtain ⟨ν,hν,hν1⟩ := exists_isHaarMeasure_eq_one hpc (by rw [hpo.interior_eq]; exact ⟨1,K.one_mem⟩)
  obtain ⟨κ,hκ,hκ1⟩ := exists_isHaarMeasure_isProbabilityMeasure (G := K)
  refine ⟨μ,ν,κ,hμ,hν,hκ,hκ1,hμ1,hν1,?_⟩
  obtain ⟨c,-,h⟩ := CompactFactorization.exists_pos_eq_smul_map_mul_prod μ P hp K hc hi ν κ
  have hmul : Measurable (fun z : P × K => (z.1 : E) * z.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hpre : (fun z : P × K => (z.1 : E) * z.2) ⁻¹' (K : Set E) =
      {p : P | (p : E) ∈ K} ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred, Set.mem_univ, and_true, SetLike.mem_coe]
    constructor
    · intro hz
      simpa using K.mul_mem hz (K.inv_mem z.2.property)
    exact fun hz => K.mul_mem hz z.2.property
  have hc1 : (c : ℝ≥0∞) = 1 := by
    rw [h, Measure.smul_apply, Measure.map_apply hmul ho.measurableSet, hpre, Measure.prod_prod,
      hν1, measure_univ, one_mul, ENNReal.smul_def, smul_eq_mul, mul_one] at hμ1
    exact hμ1
  have hc1' : c = 1 := by exact_mod_cast hc1
  rw [h, hc1', one_smul]

variable (q : E →* G)

omit [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] in
theorem lift_factorization (hs : Function.Surjective q) (P K : Subgroup G)
    (hi : ∀ x : G, ∃ p ∈ P, ∃ k ∈ K, x = p * k) (x : E) :
    ∃ p ∈ P.comap q, ∃ k ∈ K.comap q, x = p * k := by
  obtain ⟨p,hp,k,hk,h⟩ := hi (q x)
  obtain ⟨y,rfl⟩ := hs k
  refine ⟨x * y⁻¹, ?_, y, hk, by simp⟩
  change q (x * y⁻¹) ∈ P
  rwa [map_mul, map_inv, h, mul_inv_cancel_right]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

omit [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] [LocallyCompactSpace G] in
theorem haar_subProj (hq : IsProperMap q) (hs : Function.Surjective q) (P : Subgroup G)
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (P.comap q)] [BorelSpace (P.comap q)]
    (hp : IsClosed (P : Set G)) (ν : Measure (P.comap q)) [ν.IsHaarMeasure] :
    (ν.map (subProj q P)).IsHaarMeasure := by
  have hc := continuous_subProj q hq.continuous P
  have ht : IsProperMap (subProj q P) := isProperMap_of_comp_of_t2 hc
    (continuous_subtype_val (p := fun g => g ∈ P))
    (hq.comp (hp.preimage hq.continuous).isProperMap_subtypeVal)
  exact isHaarMeasure_map ν (subProj q P) hc (subProj_surj q hs P)
    (hasBasis_cocompact.tendsto_right_iff.mpr fun _ h => (ht.isCompact_preimage h).compl_mem_cocompact)

end Langlands.KazhdanPatterson.CoverInduced
