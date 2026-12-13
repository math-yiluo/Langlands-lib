import Langlands.Covering.KazhdanPatterson.RegularSlopeChamber
import Langlands.Covering.KazhdanPatterson.KPChamberDiscriminant
import Langlands.Covering.KazhdanPatterson.FiniteLeviCharacterBound
import Langlands.Covering.KazhdanPatterson.KPSimultaneousIwahori
import Langlands.Covering.KazhdanPatterson.KPJacquetTraceBound
import Langlands.Covering.KazhdanPatterson.KPCharacterBound

/-! # The uniform character estimate on translates of compact chamber representatives -/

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
open Jacquet JacquetLanglands

/-- Translation of a covered Levi element by the chosen central power lift. -/
def kpPositiveTranslate (x : leviPreimage B σ) (a : PositiveBlockScalars F B) : M :=
  (kpPositiveBlockLift σ B a).val * x

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpPositiveTranslate (x : leviPreimage B σ) (y : B.Levi F)
    (hx : projection σ x.val = B.leviEmbedding F y) (a : PositiveBlockScalars F B) :
    projection σ (kpPositiveTranslate σ B x a).val =
      B.leviEmbedding F (B.blockScalarLevi F (a.val ^ n) * y) := by
  rw [kpPositiveTranslate, Subgroup.coe_mul, map_mul, projection_kpPositiveBlockLift, hx, map_mul]
  rfl

section Chamber

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (φ : F →+* L) (hφ : _root_.Topology.IsClosedEmbedding φ)
    (hv : ∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    (x : leviPreimage B σ) (y : B.Levi F) (s : B.Levi L) (d : Fin (m + 1) → Lˣ)
    (hx : projection σ x.val = B.leviEmbedding F y) (hy : IsRegularSlopeChamber B φ y s d)

include hv hy in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
private theorem positive_chamber (a : PositiveBlockScalars F B) :
    IsRegularSlopeChamber B φ (B.blockScalarLevi F (a.val ^ n) * y) s
      (translatedDiagonal B φ (a.val ^ n) d) := by
  apply hy.translate_of_monotone hv
  intro i j hij
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  exact pow_le_pow_left₀ zero_le (a.property hij) n

include hv hφ hx hy in
private theorem positive_basis (t : Set (PositiveBlockScalars F B)) (ht : t.Finite) :
    letI := D.topology
    HasSimultaneousIwahoriBasis (kpParabolicTriple σ D hn B).U M
      (kpOppositeParabolicTriple σ D hn B).U (fun a : t => (kpPositiveTranslate σ B x a.val).val) := by
  have : Finite t := ht
  apply kpHasSimultaneousIwahoriBasis σ D hn B (fun a : t => kpPositiveTranslate σ B x a.val)
  have h (a : t) := positive_chamber (n := n) B φ hv y s d hy a.val
  refine hasSimultaneousIwahoriBasis_of_conj_diagonal φ hφ B _
    (show B.leviEmbedding L s ∈ B.leviSubgroup L from ⟨s, rfl⟩)
    (fun a : t => translatedDiagonal B φ (a.val.val ^ n) d) ?_ (fun a => (h a).block)
      (fun a => (h a).strict)
  intro a
  simp only [projection_kpPositiveTranslate σ B x y hx]
  exact (h a).diagonal

include hv hx hy in
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
private theorem positive_weight (a : PositiveBlockScalars F B) (c : ℂ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    letI := D.locallyCompactSpace
    let u := kpPositiveTranslate σ B x a
    ‖kpBlockDiscriminantFactor B y *
      (((kpParabolicTriple σ D hn B).inverseHalfModulus u : ℂ) * c)‖ =
        kpWeylDiscriminantFactor (projection σ u.val) * ‖c‖ := by
  have h := positive_chamber (n := n) B φ hv y s d hy a
  have he := norm_kpBlockDiscriminantFactor_mul_inverseHalfModulus B σ D hn φ hv _ s _
    h.diagonal h.strict _ (projection_kpPositiveTranslate σ B x y hx a) c
  rw [kpBlockDiscriminantFactor_scalar] at he
  exact he

end Chamber

include hn in
set_option maxHeartbeats 1800000 in
/-- A compact bound controls all positive translates of regular ordered chamber
representatives in that compact set, uniformly in the splitting field. -/
theorem kpChamberCharacterBound (K : Set (GeneralLinear (m + 1) F)) (hK : IsCompact K) :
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
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε),
      ∀ hπ : IsSquareIntegrableModCenter π.obj.representation μ, π.obj.IsIrreducible →
      ∀ Θ : E → ℂ,
      (∀ g, IsRegularSemisimple (projection σ g) → HasCharacterValue π.obj.representation hπ.1 g (Θ g)) →
      (∀ W : Set E, IsCompact W → HasKPCharacterBoundOn σ Θ W) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
        [IsNonarchimedeanLocalField L] (φ : F →+* L), _root_.Topology.IsClosedEmbedding φ →
        (∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) →
        ∀ (x : leviPreimage B σ) (y : B.Levi F) (s : B.Levi L) (d : Fin (m + 1) → Lˣ),
          projection σ x.val = B.leviEmbedding F y → projection σ x.val ∈ K →
          IsRegularSlopeChamber B φ y s d → ∀ a : PositiveBlockScalars F B,
          let u := kpPositiveTranslate σ B x a
          kpWeylDiscriminantFactor (projection σ u.val) * ‖Θ u.val‖ ≤ C := by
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
  intro μ _ π hπ hir Θ hΘ hcompact
  let T := kpParabolicTriple σ D hn B
  let O := (kpOppositeParabolicTriple σ D hn B).U
  let z := kpPositiveBlockLift σ B
  obtain ⟨hJ, htrace⟩ := hasFiniteCentralTraceBound_kpNormalizedJacquet σ D hn B ε μ π hπ hir
  let : MeasurableSpace T.M := borel T.M
  have : BorelSpace T.M := ⟨rfl⟩
  have : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  have htransfer := hasFiniteLeviCharacterBound_of_trace T O π.obj hπ.1 z
  obtain ⟨t, C, ht, hC, hbound⟩ := htransfer hJ htrace
  let W := projection σ ⁻¹' K
  have hW : IsCompact W := (isProperMap_projection σ D hn).isCompact_preimage hK
  let U := ⋃ a ∈ t, (fun g : E => (z a).val.val * g) '' W
  have hU : IsCompact U := ht.isCompact_biUnion fun _ _ => hW.image (continuous_const.mul continuous_id)
  obtain ⟨A, hA, hsmall⟩ := hcompact U hU
  refine ⟨C * A, mul_nonneg hC hA, ?_⟩
  intro L _ _ _ _ φ hφ hv x y s d hx hxK hy a
  let u := kpPositiveTranslate σ B x
  have hreg (i) : IsRegularSemisimple (projection σ (u i).val) := by
    rw [show projection σ (u i).val = _ from projection_kpPositiveTranslate σ B x y hx i]
    exact (positive_chamber (n := n) B φ hv y s d hy i).regular
  have hw (i) := positive_weight σ D hn B φ hv x y s d hx hy i (Θ (u i).val)
  have h := hbound x (fun i => Θ (u i).val) (positive_basis σ D hn B φ hφ hv x y s d hx hy)
    (fun i => hΘ _ (hreg i)) (kpBlockDiscriminantFactor B y) A hA
  refine (hw a).symm.le.trans (h ?_ a)
  intro i hi
  exact (hw i).le.trans (hsmall (u i).val
    (Set.mem_iUnion₂.mpr ⟨i, hi, x.val, hxK, rfl⟩) (hreg i))

end Langlands.KazhdanPatterson
