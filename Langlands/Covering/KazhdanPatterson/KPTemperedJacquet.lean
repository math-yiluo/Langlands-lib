import Langlands.Covering.KazhdanPatterson.KPTemperedRay
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori
import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement

/-! # The necessary Jacquet inequalities on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

set_option quotPrecheck false
local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit

theorem kpTempered_uniformizer_lt : ValuativeRel.valuation F ((ϖ : Fˣ) : F) < 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hπ : e (ValuativeRel.valuation F ((ϖ : Fˣ) : F)) = WithZero.exp (-1) :=
    (LocalFieldData.ofInstances F).discreteValuation_uniformizer
  rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
  norm_num

include hn in
private theorem exists_strictPoint : ∃ (z : Subgroup.center (leviPreimage B σ))
    (a : Fin B.length → Fˣ), projection σ z.val.val = B.blockScalar F a ∧
      StrictMono (fun i => ValuativeRel.valuation F (a i : F)) := by
  let t : Fin B.length → Fˣ := fun i => (ϖ) ^ (B.length - i.val)
  let x : leviPreimage B σ := ⟨sectionMap σ (B.blockScalar F t), B.blockScalarLevi F t, rfl⟩
  have hx : x ^ n ∈ Subgroup.center (leviPreimage B σ) := by
    apply pow_mem_center_of_coveredLeviBlockProjection_mem_center σ B x
    have he : coveredLeviBlockProjection B σ x = B.blockScalarLevi F t := by
      apply B.leviEmbedding_injective F
      rw [leviEmbedding_coveredLeviBlockProjection]
      rfl
    rw [he, Subgroup.mem_center_iff]
    exact fun y => (B.blockScalarLevi_commute F t y).symm
  refine ⟨⟨x ^ n, hx⟩, t ^ n, ?_, ?_⟩
  · change projection σ (x.val ^ n) = _
    rw [map_pow, map_pow]
    rfl
  · intro i j hij
    simp only [Pi.pow_apply, t, Units.val_pow_eq_pow_val, map_pow, ← pow_mul]
    apply pow_lt_pow_right_of_lt_one₀ ?_ (kpTempered_uniformizer_lt (F := F))
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero fun h => hn (by simp [h]))
    · exact (ValuativeRel.valuation F).pos_iff.mpr (Units.ne_zero _)

private theorem unique_cover_factors :
    letI := D.topology
    let T := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    ∀ l ∈ O.U, ∀ m ∈ T.M, ∀ u ∈ T.U, ∀ l' ∈ O.U, ∀ m' ∈ T.M, ∀ u' ∈ T.U,
      l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u' := by
  let := D.topology
  intro T O l hl m hm u hu l' hl' m' hm' u' hu' he
  change l ∈ (kpOppositeRadicalSection σ hn B).range at hl
  change l' ∈ (kpOppositeRadicalSection σ hn B).range at hl'
  change u ∈ (kpRadicalSection σ hn B).range at hu
  change u' ∈ (kpRadicalSection σ hn B).range at hu'
  obtain ⟨a, rfl⟩ := hl
  obtain ⟨a', rfl⟩ := hl'
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨b', rfl⟩ := hu'
  let L : Subgroup (GeneralLinear r F) := ⊤
  let t : B.iwahoriLower F L × B.iwahoriLevi F L × B.iwahoriUpper F L :=
    (⟨a.val, ⟨trivial, a.property⟩⟩, ⟨projection σ m, ⟨trivial, hm⟩⟩, ⟨b.val, ⟨trivial, b.property⟩⟩)
  let t' : B.iwahoriLower F L × B.iwahoriLevi F L × B.iwahoriUpper F L :=
    (⟨a'.val, ⟨trivial, a'.property⟩⟩, ⟨projection σ m', ⟨trivial, hm'⟩⟩, ⟨b'.val, ⟨trivial, b'.property⟩⟩)
  have ht : t = t' := B.iwahoriProduct_injective F L (Subtype.ext (by
    simpa only [BlockShape.iwahoriProduct_val, t, t', map_mul, projection_kpRadicalSection,
      projection_kpOppositeRadicalSection] using congrArg (projection σ) he))
  have ha : a = a' := Subtype.ext (congrArg (fun x => x.1.val) ht)
  have hb : b = b' := Subtype.ext (congrArg (fun x => x.2.2.val) ht)
  subst a' b'
  exact ⟨rfl, mul_left_cancel (mul_right_cancel he), rfl⟩

set_option maxHeartbeats 1000000 in
/-- Temperedness bounds each eigenvalue at a weakly contracting block scalar. -/
theorem kpTemperedJacquet_norm_le_one (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε)
    (z : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ)
    (hz : projection σ z.val.val = B.blockScalar F a)
    (ha : Monotone (fun i => ValuativeRel.valuation F (a i : F))) :
    letI := D.topology
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter π.obj.representation μ →
      ∀ (c : ℂ), Module.End.HasEigenvalue
        (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation z.val) c → ‖c‖ ≤ 1 := by
  cases r with
  | zero => omega
  | succ k =>
    let := D.topology
    let := D.isTopologicalGroup
    let : LocallyCompactSpace (GeneralLinear (k+1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (k+1)
    let := D.locallyCompactSpace
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    intro _ μ _ ht c hc
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    let T := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    let e := kpNormalizedJacquetCoinvariantEquiv B σ D hn ε π
    refine Jacquet.norm_le_one_of_tempered_weakContraction μ π.obj.representation ht T.U T.M O.U
      T.closed_U T.normalizes O.normalizes (unique_cover_factors σ D hn B)
      (center_le_leviPreimage B σ) z ?_ c (e.toLinearEquiv v) (fun h => hv.2 (e.toLinearEquiv.injective (h.trans (map_zero e.toLinearEquiv).symm))) ?_
    · intro L
      obtain ⟨W, hW, hWL⟩ := isOpen_induced_iff.mp L.isOpen
      have h1W : (1 : σ.Extension) ∈ W := by
        have : (1 : T.M) ∈ (Subtype.val : T.M → σ.Extension) ⁻¹' W := by
          rw [hWL]
          exact L.one_mem
        exact this
      obtain ⟨K, hK, hKW, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn W (hW.mem_nhds h1W)
      obtain ⟨b, t, hb, hmono⟩ := exists_strictPoint σ hn B
      refine ⟨K, hK, ?_, (hdata B).2.1 z a hz ha, b, (hdata B).2.2 b t hb hmono⟩
      intro m hm
      change m ∈ (L : Set T.M)
      rw [← hWL]
      exact hKW hm
    · exact ((e.toIntertwiningMap.isIntertwining _ _ z.val v).symm.trans
        ((congrArg e.toLinearEquiv hv.apply_eq_smul).trans (map_smul e.toLinearEquiv c v)))

/-- The non-strict bound along any prefix of blocks, including the full prefix. -/
theorem kpTemperedJacquet_prefix_norm_le_one (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) (j : ℕ) :
    letI := D.topology
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter π.obj.representation μ →
      ∀ (c : ℂ), Module.End.HasEigenvalue (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation
        (kpLeviPrefixUniformizerPower σ B j)) c → ‖c‖ ≤ 1 := by
  let a : Fin B.length → Fˣ := fun i => if i.val < j then ϖ else 1
  refine kpTemperedJacquet_norm_le_one σ D hn B hr ε π
    ⟨_, kpLeviPrefixUniformizerPower_mem_center σ B j⟩ (a ^ n) ?_ ?_
  · rw [← leviEmbedding_coveredLeviBlockProjection, coveredLeviBlockProjection_kpLeviPrefixUniformizerPower,
        map_pow, map_pow]
    rfl
  · intro i k hik
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    apply pow_le_pow_left₀ zero_le
    unfold a
    split_ifs with h h' h'
    · exact le_rfl
    · simpa using (kpTempered_uniformizer_lt (F := F)).le
    · omega
    · exact le_rfl

end Langlands.KazhdanPatterson
