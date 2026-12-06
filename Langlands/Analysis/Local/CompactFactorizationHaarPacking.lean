import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Analysis.Local.DiscreteSubgroupHaarPacking

/-! # Haar packing of discrete subgroup cosets in a compact factorization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.CompactFactorization

open Filter Function _root_.MeasureTheory _root_.MeasureTheory.Measure Set Topology
open scoped ENNReal

universe u v

/-- In a compact factorization `G = Q K`, thicken finitely many distinct cosets of
`Γ ∩ Q` in a discrete subgroup `Γ` by a single small identity neighborhood.
If the `Q` coordinates of the resulting set admit left reduction into a compact
set `S` by `Γ ∩ Q`, the cardinality is bounded by a fixed multiple of the
left Haar measure of `S`. -/
def CompactFactorizationHaarPackingStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G), IsDiscrete (Γ : Set G) →
    ∀ (Q K : Subgroup G), IsClosed (Q : Set G) → IsCompact (K : Set G) →
      (∀ g : G, ∃ q ∈ Q, ∃ k ∈ K, g = q * k) →
      ∀ (μ : Measure G) [IsHaarMeasure μ]
        (μQ : Measure Q) [IsHaarMeasure μQ],
        ∃ V : Set G, IsCompact V ∧ V ∈ 𝓝 (1 : G) ∧
          ∃ C : ℝ≥0∞, C ≠ ∞ ∧
            ∀ {ι : Type v} [Fintype ι] (γ : ι → Γ),
              (Function.Injective fun p : (Γ.comap Q.subtype) × ι =>
                ((p.1.val : Q) : G) * (γ p.2 : G)) →
              ∀ (S : Set Q), IsCompact S →
                (∀ (q : Q) (k : K) (i : ι) (x : G), x ∈ V →
                  (q : G) * (k : G) = (γ i : G) * x →
                  ∃ η : Γ.comap Q.subtype, η.val * q ∈ S) →
                (Fintype.card ι : ℝ≥0∞) ≤ C * μQ S

theorem compactFactorizationHaarPacking : CompactFactorizationHaarPackingStatement.{u, v} := by
  classical
  intro G _ _ _ _ _ _ _ _ Γ hΓ Q K hQ hK hQK μ _ μQ _
  let H := Γ.comap Q.subtype
  let : DiscreteTopology Γ := isDiscrete_iff_discreteTopology.mp hΓ
  let : Countable Γ := countable_of_Lindelof_of_discrete
  let : Countable H := Function.Injective.countable
    (f := fun η : H => (⟨η.val.val, η.property⟩ : Γ)) fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Γ => (z : G)) h))
  let : LocallyCompactSpace Q := hQ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology Q := inferInstanceAs (SecondCountableTopology (Q : Set G))
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  let : BorelSpace Q := inferInstanceAs (BorelSpace (Q : Set G))
  let : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  let μK : Measure K := Measure.haar
  let ν := μQ.prod μK
  let f (z : Q × K) : G := z.1.val * z.2.val
  have hf : Measurable f :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  obtain ⟨c, _, hμ⟩ := exists_pos_eq_smul_map_mul_prod μ Q hQ K hK hQK μQ μK
  obtain ⟨V, hVc, hVn, _, hV⟩ :=
    Langlands.MeasureTheory.exists_isCompact_pairwiseDisjoint_leftTranslate Γ hΓ
      (Filter.univ_mem : (Set.univ : Set G) ∈ 𝓝 (1 : G))
  have hV0 := (measure_pos_of_mem_nhds μ hVn).ne'
  have hVtop : μ V ≠ ∞ := hVc.measure_lt_top.ne
  refine ⟨V, hVc, hVn, (μ V)⁻¹ * (c * μK univ),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hV0)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μK univ)), ?_⟩
  intro ι _ γ hγ S hSc hcover
  let A (g : G) := (g * ·) '' V
  let W := ⋃ i, A (γ i)
  let P := f ⁻¹' W
  let T := S ×ˢ (univ : Set K)
  let j (η : H) : Q × K := (η.val, 1)
  let E (η : H) := ((j η)⁻¹ * ·) ⁻¹' P ∩ T
  have hA (g : G) : MeasurableSet (A g) :=
    (hVc.image (continuous_const.mul continuous_id)).measurableSet
  have hW : MeasurableSet W := MeasurableSet.iUnion fun i => hA (γ i)
  have hP : MeasurableSet P := hf hW
  have hE (η : H) : MeasurableSet (E η) :=
    (measurable_const_mul _ hP).inter (hSc.measurableSet.prod MeasurableSet.univ)
  have hmass (g : G) : μ (A g) = μ V := by
    have hpre : A g = (g⁻¹ * ·) ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [mul_assoc] using hw
      · intro hz
        exact ⟨g⁻¹ * z, hz, by simp⟩
    rw [hpre, measure_preimage_mul]
  have hWdis : Pairwise (Disjoint on fun i => A (γ i)) := by
    intro i i' hii'
    apply hV (γ i).property (γ i').property
    intro h
    exact hii' (congrArg Prod.snd (@hγ (1, i) (1, i') (show
      ((1 : H).val : G) * (γ i : G) = ((1 : H).val : G) * (γ i' : G) by
      rw [h])))
  have hWmass : μ W = (Fintype.card ι : ℝ≥0∞) * μ V := by
    rw [measure_iUnion hWdis (fun i => hA (γ i))]
    simp only [hmass, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hact (η : H) (p : Q × K) : f (j η * p) = (η.val : G) * f p := by
    simp only [f, j, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, one_mul, mul_assoc]
  have hjinv (η : H) : (j η)⁻¹ = j η⁻¹ := by simp [j]
  have htranslate {η : H} {p : Q × K} (hp : p ∈ E η) :
      ∃ i, f p ∈ A ((η.val : G) * (γ i : G)) := by
    have hp' : f ((j η)⁻¹ * p) ∈ W := hp.1
    rw [hjinv, hact] at hp'
    obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.mp hp'
    change (γ i : G) * x = (η⁻¹.val : G) * f p at he
    refine ⟨i, x, hx, ?_⟩
    change ((η.val : G) * (γ i : G)) * x = f p
    rw [mul_assoc, he]
    simp
  have hEdis : Pairwise (Disjoint on E) := by
    intro η η' hne
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨i, hi⟩ := htranslate hp
    obtain ⟨i', hi'⟩ := htranslate hp'
    have hne' : (η.val : G) * (γ i : G) ≠ (η'.val : G) * (γ i' : G) :=
      fun h => hne (congrArg Prod.fst (@hγ (η, i) (η', i') h))
    exact disjoint_left.mp (hV (Γ.mul_mem η.property (γ i).property)
      (Γ.mul_mem η'.property (γ i').property) hne') hi hi'
  have hPsub : P ⊆ ⋃ η : H, (j η * ·) ⁻¹' E η := by
    intro p hp
    have hp' : f p ∈ W := hp
    obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.mp hp'
    obtain ⟨η, hη⟩ := hcover p.1 p.2 i x hx he.symm
    refine Set.mem_iUnion.mpr ⟨η, ?_, hη, trivial⟩
    change (j η)⁻¹ * (j η * p) ∈ P
    simpa using hp
  have hν : ν P ≤ μQ S * μK univ := calc
    _ ≤ ν (⋃ η : H, (j η * ·) ⁻¹' E η) := measure_mono hPsub
    _ ≤ ∑' η : H, ν ((j η * ·) ⁻¹' E η) := measure_iUnion_le _
    _ = ∑' η : H, ν (E η) := tsum_congr fun η => measure_preimage_mul ν (j η) (E η)
    _ = ν (⋃ η : H, E η) := (measure_iUnion hEdis hE).symm
    _ ≤ ν T := measure_mono (iUnion_subset fun _ => inter_subset_right)
    _ = _ := Measure.prod_prod _ _
  have hbound : (Fintype.card ι : ℝ≥0∞) * μ V ≤ (c : ℝ≥0∞) * (μQ S * μK univ) := by
    rw [← hWmass, hμ, Measure.smul_apply, Measure.map_apply hf hW, ENNReal.smul_def]
    exact mul_le_mul_right hν _
  calc
    (Fintype.card ι : ℝ≥0∞) = (μ V)⁻¹ * ((Fintype.card ι : ℝ≥0∞) * μ V) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hV0 hVtop, mul_one]
    _ ≤ (μ V)⁻¹ * ((c : ℝ≥0∞) * (μQ S * μK univ)) := mul_le_mul_right hbound _
    _ = _ := by ac_rfl

end Langlands.CompactFactorization
