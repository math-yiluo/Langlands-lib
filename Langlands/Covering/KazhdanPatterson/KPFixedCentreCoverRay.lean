import Langlands.Covering.KazhdanPatterson.KPFixedCentreContractingTest
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularMass
import Langlands.Covering.KazhdanPatterson.CoverUniformAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.KPAdjacentCentralScalar

/-! # A common contracting ray for a family on the cover -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory Jacquet
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- The positive moments of two finite multisets of units determine the
same cardinality even if some of their positive moments are zero. -/
theorem kp_card_eq_of_power_traces (x y : Multiset ℂˣ)
    (h : ∀ k : ℕ, 0 < k → (x.map fun z : ℂˣ => (z : ℂ) ^ k).sum =
      (y.map fun z : ℂˣ => (z : ℂ) ^ k).sum) : x.card = y.card := by
  let m : Option Unit → Multiset ℂˣ := fun i => i.elim y (fun _ => x)
  let s := fun i => (m i).map (fun z : ℂˣ => (z : ℂ))
  have hz (i) : 0 ∉ s i := by
    intro h0
    obtain ⟨z, _, he⟩ := Multiset.mem_map.mp h0
    exact z.ne_zero he
  have hp := hasSum_kpMultisetCard (fun _ => 1) s hz (Set.toFinite _) (fun k hk => by
    simp [s, m, Multiset.map_map, h k hk])
  have he := hp.unique (hasSum_fintype _)
  simpa [s, m] using he.symm

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (r + 1))

local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

/-- Powers of the uniformizer in decreasing order, ending with exponent zero. -/
def kpRayScalar (i : Fin B.length) : Fˣ := (ϖ) ^ (B.length - 1 - i.val)

include hn in
theorem strictMono_kpRayScalar : StrictMono (fun i =>
    ValuativeRel.valuation F (((kpRayScalar (F := F) B ^ n) i : Fˣ) : F)) := by
  have hϖ : ValuativeRel.valuation F ((ϖ : Fˣ) : F) < 1 := by
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    have he : e (ValuativeRel.valuation F ((ϖ : Fˣ) : F)) = WithZero.exp (-1) :=
      (LocalFieldData.ofInstances F).discreteValuation_uniformizer
    rw [← e.strictMono.lt_iff_lt, he, map_one, WithZero.exp_lt_one_iff]
    norm_num
  intro i j hij
  have h : i.val < j.val := hij
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  simp only [Pi.pow_apply, kpRayScalar, Units.val_pow_eq_pow_val, map_pow, ← pow_mul]
  apply pow_lt_pow_right_of_lt_one₀ ?_ hϖ
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hn'
  · exact (ValuativeRel.valuation F).pos_iff.mpr (Units.ne_zero _)

set_option maxHeartbeats 2400000 in
/-- At arbitrarily small levels the covered scalar ray has bounded
exponential expansions simultaneously for all the given models. A nonzero
source Jacquet quotient guarantees positive source size. -/
theorem exists_kpCoverRay
    (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (r + 1))
    {I : Type} {V : Option I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (π : ∀ i, Representation ℂ σ.Extension (V i)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (W : OpenSubgroup σ.Extension)
      (hπ : ∀ i, IsAdmissible (π i)), (∀ i, (π i).IsIrreducible) →
      Nontrivial (Coinvariants (π none) (kpParabolicTriple σ D hn B).U) →
    ∃ (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension))
      (t : Subgroup.center (leviPreimage B σ)) (z : Option I → Multiset ℂˣ), K ≤ W ∧
      t.val.val = coverBlockScalarPower B σ n (kpRayScalar B) ∧
      IsIwahoriContraction K (kpParabolicTriple σ D hn B).U (leviPreimage B σ) (kpOppositeParabolicTriple σ D hn B).U t.val.val ∧
      (z none).card ≠ 0 ∧ (∃ d : ℕ, 0 < d ∧ ∀ i, (z i).card ≤ d) ∧
      (∀ i, Nonempty ((π i).Equiv (π none)) → (z i).card = (z none).card) ∧
      (∀ i, (z i).card = Module.finrank ℂ (fixedVectors
        (action (π i) (kpParabolicTriple σ D hn B).U (leviPreimage B σ) (kpParabolicTriple σ D hn B).normalizes) (K.toSubgroup.comap (leviPreimage B σ).subtype))) ∧
      ∀ (i : Option I) (k : ℕ), 0 < k → Character.distribution μ (π i) (hπ i)
        (kpContractingTest μ K hK t.val.val k) = ((z i).map (fun a : ℂˣ => (a : ℂ) ^ k)).sum := by
  let := D.topology
  let := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ haar W hπ hirr hnt
  obtain ⟨y, hy⟩ := exists_ne (0 : Coinvariants (π none) (kpParabolicTriple σ D hn B).U)
  obtain ⟨x, rfl⟩ := mk_surjective (π none) (kpParabolicTriple σ D hn B).U y
  obtain ⟨J, hJ⟩ := (hπ none).1 x
  obtain ⟨K, hK, hsub, hc⟩ := exists_kpBlockIwahoriContractions σ D hn _
    (Filter.inter_mem W.mem_nhds_one J.mem_nhds_one)
  obtain ⟨t, ht⟩ := coverBlockScalarPower_mem_center B σ n (fun a => Subtype.ext a.property) (kpRayScalar B)
  have hp : projection σ t.val.val = B.blockScalar F (kpRayScalar B ^ n) := by
    rw [ht, coverBlockScalarPower, map_pow, map_pow]
    rfl
  have hg := (hc B).2.2 t _ hp (strictMono_kpRayScalar hn B)
  have hMN : (leviPreimage B σ) ≤ Subgroup.normalizer (kpParabolicTriple σ D hn B).U := (kpParabolicTriple σ D hn B).normalizes
  choose z hz hb he using fun i => exists_kpContractingTest_roots μ K hK hMN t (π i) (hπ i) hg
  refine ⟨K, hK, t, z, fun _ hx => (hsub hx).1, ht, hg, ?_, ?_, ?_, hz, he⟩
  · have hx : x ∈ fixedVectors (π none) K.toSubgroup := fun k => hJ ⟨k, (hsub k.property).2⟩
    let q := fixedJacquetMap (π none) (kpParabolicTriple σ D hn B).U (leviPreimage B σ) hMN K.toSubgroup
    have := finiteDimensional_fixedVectors_action_of_iwahoriContraction (π none) (hπ none).1 hK hg hMN
      ((hπ none).2 K)
    have : Nontrivial (fixedVectors (action (π none) (kpParabolicTriple σ D hn B).U (leviPreimage B σ) hMN) (K.toSubgroup.comap (leviPreimage B σ).subtype)) :=
      ⟨⟨q ⟨x, hx⟩, 0, fun h => hy (congrArg Subtype.val h)⟩⟩
    rw [hz]
    exact Module.finrank_pos.ne'
  · obtain ⟨d, hd⟩ := cover_uniformAdmissibility σ D hn K
    exact ⟨d + 1, Nat.succ_pos _, fun i => (hb i).trans ((Module.finrank_le_of_rank_le
      (hd _ (π i) (hπ i).1 (hirr i))).trans (Nat.le_succ d))⟩
  · rintro i ⟨e⟩
    apply kp_card_eq_of_power_traces
    intro k hk
    rw [← he i k hk, ← he none k hk, Character.distribution_eq_of_equivariant μ
      (π i) (hπ i) (π none) (hπ none) e.toLinearEquiv
      (fun a x => LinearMap.congr_fun (e.isIntertwining' a) x)]

end Langlands.KazhdanPatterson
