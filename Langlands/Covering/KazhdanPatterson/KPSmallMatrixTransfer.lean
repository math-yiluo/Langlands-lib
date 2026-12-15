import Langlands.Covering.KazhdanPatterson.KPMatrixPowerTransfer
import Langlands.Covering.KazhdanPatterson.KPSmallPowerTransfer
import Langlands.Covering.KazhdanPatterson.KPTorsionStarSign
import Langlands.BaseChange.SemisimpleOrbitalVanishing

/-! # Small-support transfer for the corrected star map -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula GeneralLinear

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open NormalizedTwoCocycle.Extension (inl projection_inl)
open private test_mem from Langlands.Covering.KazhdanPatterson.KPMatrixPowerTransfer
open private BaseChange.charpoly_separable_of_mem_regularSet from
  Langlands.BaseChange.SemisimpleOrbitalVanishing

def KPSmallMatrixTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} {ζ : F}, 0 < r → IsPrimitiveRoot ζ n →
    ∀ (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))),
    letI := D.topology
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∃ U ∈ 𝓝 (1 : GeneralLinear r F), ∀ φ : SchwartzBruhat σ.Extension,
      (∀ a, φ a ≠ 0 → projection σ a ∈ U) → ∃ f : SchwartzBruhat (GeneralLinear r F),
      ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H c x)

set_option maxHeartbeats 1200000 in
theorem kpSmallMatrixTransfer : KPSmallMatrixTransferStatement := by
  intro F _ _ _ _ _ r n ζ hr hζ hn κ H c D
  let R := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  let := D.topology
  have := D.isTopologicalGroup
  intro σ
  let p := kpTwistedStarMap hn κ H c
  have hc (u : σ.Extension) (z : G) : p (projection σ u * z * (projection σ u)⁻¹) =
      u * p z * u⁻¹ := by
    have he := kpTwistedStarMap_conj hn κ H c (projection σ u⁻¹) z
    change p ((projection σ u⁻¹)⁻¹ * z * projection σ u⁻¹) =
      (sectionMap σ (projection σ u⁻¹))⁻¹ * p z * sectionMap σ (projection σ u⁻¹) at he
    rw [sectionMap_inv_mul_mul_eq_of_projection, map_inv, inv_inv, inv_inv] at he
    exact he
  let : NeZero r := ⟨hr.ne'⟩
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : LocallyCompactSpace G :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)).locallyCompactSpace
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  have hp (s : G) (hs : s ^ n = 1) : ∃ y, projection σ y = 1 ∧
      Tendsto p (𝓝[{z : G | z.val ^ n ∈ regularSet F R}] s) (𝓝 y) := by
    rcases Nat.even_or_odd n with he | ho
    · have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
      obtain ⟨e,he'⟩ := kpTorsionStarSign hr hζ hn' he s hs
      let a := inl σ (kpDeterminantStarCorrection H c s)
      let b := inl σ (kpSignRootOfUnity he e)
      have ht : Continuous (fun z => a * (b * kpNthPowerLift σ n z)) :=
        continuous_const.mul (continuous_const.mul (continuous_kpNthPowerLift σ D hA))
      refine ⟨a * (b * kpNthPowerLift σ n s), ?_, (ht.continuousWithinAt.tendsto).congr' ?_⟩
      · simp only [a, b, map_mul, projection_inl, kpNthPowerLift, map_pow, projection_sectionMap,
          hs, one_mul]
      filter_upwards [self_mem_nhdsWithin, he'.filter_mono nhdsWithin_le_nhds,
        (kpDeterminantStarCorrection_eventually hn H c s).filter_mono nhdsWithin_le_nhds]
        with z hz h1 h2
      change z.val ^ n ∈ regularSet F R at hz
      rw [← Units.val_pow_eq_pow_val] at hz
      have hrz : IsRegularSemisimple (z ^ n) := BaseChange.charpoly_separable_of_mem_regularSet hz
      dsimp only [p]
      rw [kpTwistedStarMap, h2, kpStarMap, dite_eq_left he, h1 hrz]
    · exact ⟨p s, (projection_kpTwistedStarMap hn κ H c s).trans hs,
        (continuous_kpTwistedStarMap_of_odd hn κ H c D ho).continuousWithinAt⟩
  obtain ⟨W,hW,hf⟩ := kpSmallPowerTransfer (F := F) (τ := σ) D hζ hn hA
    (Measure.haar : Measure G) p (projection_kpTwistedStarMap hn κ H c) hc hp
  refine ⟨Units.val ⁻¹' W, (Units.continuous_val.tendsto (1 : G)) hW, ?_⟩
  intro φ hφ
  obtain ⟨b,hb,hm⟩ := hf φ hφ
  exact ⟨⟨_, test_mem n b hb⟩, fun x hx => kpMatrixHecke (D := D) (hm x.val) hx⟩

#check KPSmallMatrixTransferStatement
end Langlands.KazhdanPatterson
