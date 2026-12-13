import Langlands.Covering.KazhdanPatterson.FiniteCentralTraceBound
import Langlands.Covering.KazhdanPatterson.KPAdjacentCentralScalar
import Langlands.Covering.KazhdanPatterson.KPTemperedJacquet
import Langlands.Covering.KazhdanPatterson.KPTemperedSufficiency
import Langlands.Covering.KazhdanPatterson.KPMaximalRay
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof

/-! # Finite control of the normalized Jacquet trace in the positive chamber -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (B : BlockShape (m + 1)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E
local notation "M" => leviPreimage B σ

/-- Block scalars whose absolute values are nondecreasing along the blocks. -/
abbrev PositiveBlockScalars (F : Type) [Field F] [ValuativeRel F] {r : ℕ} (B : BlockShape r) :=
  {a : Fin B.length → Fˣ // Monotone (fun i => ValuativeRel.valuation F (a i : F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem root_pow (x : rootsOfUnity n F) : x ^ n = 1 := Subtype.ext x.property

/-- Lift the positive chamber of block scalars to the center of the covered Levi
by taking the covering degree power. -/
def kpPositiveBlockLift (a : PositiveBlockScalars F B) : Subgroup.center M :=
  (coverBlockScalarPower_mem_center B σ n root_pow a.val).choose

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpPositiveBlockLift (a : PositiveBlockScalars F B) :
    projection σ (kpPositiveBlockLift σ B a).val.val = B.blockScalar F (a.val ^ n) := by
  have he : (kpPositiveBlockLift σ B a).val.val = coverBlockScalarPower B σ n a.val :=
    (coverBlockScalarPower_mem_center B σ n root_pow a.val).choose_spec
  rw [he, coverBlockScalarPower, map_pow, map_pow]
  rfl

set_option maxHeartbeats 1400000 in
/-- On every standard covered Levi, finitely many positive central translates
bound all such translates of the normalized Jacquet distribution. -/
theorem hasFiniteCentralTraceBound_kpNormalizedJacquet :
    letI := D.topology
    letI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (m + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    haveI := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    haveI := D.nonarchimedeanGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    haveI : LocallyCompactSpace M := (kpParabolicTriple σ D hn B).closed_M.locallyCompactSpace
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε),
      IsSquareIntegrableModCenter π.obj.representation μ → π.obj.IsIrreducible →
      let J := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
      ∃ hJ : J.IsAdmissible, HasFiniteCentralTraceBound J hJ (kpPositiveBlockLift σ B) := by
  let := D.topology
  let := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  have := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := D.nonarchimedeanGroup
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : LocallyCompactSpace M := (kpParabolicTriple σ D hn B).closed_M.locallyCompactSpace
  intro μ _ π hπ hir J
  have htemp := tempered_of_maximal_unitDisc F _ _ (Nat.succ_pos m) hn σ D ε π μ
    hπ.1 ⟨hπ.2.choose⟩ (fun i => maximal_unitDisc_of_squareIntegrable σ D hn ε π i μ hπ.1 hπ.2)
  have hJ : J.IsAdmissible := kpJacquetAdmissibility F _ _ σ D hn B π.obj hπ.1
  refine ⟨hJ, hasFiniteCentralTraceBound_of_eigenvalues J hJ
    (kpNormalizedJacquet_hasFiniteLength_of_isIrreducible σ D hn ε B π hir) _ ?_⟩
  intro a
  refine kpTemperedJacquet_norm_le_one σ D hn B (Nat.succ_pos m) ε π
    (kpPositiveBlockLift σ B a) (a.val ^ n) (projection_kpPositiveBlockLift σ B a) ?_ μ htemp
  intro i j hij
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  exact pow_le_pow_left₀ zero_le (a.property hij) n

end Langlands.KazhdanPatterson
