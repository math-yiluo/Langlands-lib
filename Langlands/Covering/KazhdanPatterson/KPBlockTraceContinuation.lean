import Langlands.Covering.KazhdanPatterson.KPTemperedInducedTrace
import Langlands.Covering.KazhdanPatterson.KPComposedPowerTwist
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.CoverTwoBlockHermitian

/-! # Trace continuation for normalized induction of block twists -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Induction MeasureTheory HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The block power character inflated to the covered parabolic. -/
def kpParabolicBlockPower (a : Fin B.length → ℝ) :
    letI := D.topology
    (kpParabolicTriple σ D hn B).P →* ℂˣ :=
  letI := D.topology
  (coveredLeviBlockRealPowerCharacter B σ a).comp (kpParabolicTriple σ D hn B).projection

set_option backward.isDefEq.respectTransparency false in
theorem kpParabolicBlockPower_compact (a : Fin B.length → ℝ) :
    letI := D.topology
    let T := kpParabolicTriple σ D hn B
    ∀ C : Subgroup T.P, IsCompact (C : Set T.P) → C ≤ (kpParabolicBlockPower σ D hn B a).ker := by
  obtain ⟨J, rfl⟩ : ∃ J, kpRootShape r J = B := ⟨_, kpRootShape_leviRootSubsetEquiv r B⟩
  let := D.topology
  intro T C hC x hx
  apply MonoidHom.mem_ker.mpr
  exact coveredLeviBlockRealPowerCharacter_eq_one_of_isCompact σ D J a (C.map T.projection)
    (hC.image (continuous_kpParabolicTriple_projection σ D hn _)) ⟨x, hx, rfl⟩

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (τ : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B) (a : Fin B.length → ℝ)

local notation "X" u => _root_.CategoryTheory.Functor.obj (coveredLeviBlockComposedPowerTwist B σ D ε a u) τ
local notation "I" u => (_root_.CategoryTheory.Functor.obj (kpNormalizedInduction σ D hn ε B) (X u))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A twist on the Levi pulls through the normalizing scalar in the inducing action. -/
theorem kpInducingRepresentation_composedPower (u : ℂˣ →* ℂˣ) :
    letI := D.topology
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := D.isTopologicalGroup
    kpInducingRepresentation σ D hn B (X u).obj =
      twist (u.comp (kpParabolicBlockPower σ D hn B a))
        (kpInducingRepresentation σ D hn B τ.obj) := by
  let := D.topology
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let := D.isTopologicalGroup
  let T := kpParabolicTriple σ D hn B
  ext p v
  let d : ℂ := (1 : ℂˣ).val * (T.halfModulus (T.projection p) : ℂ)
  let z : ℂ := u (kpParabolicBlockPower σ D hn B a p)
  let w := τ.obj.representation (T.projection p) v
  change d • z • w = z • d • w
  exact smul_comm d z w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- One finite sum computes the normalized induced trace for all postcompositions. -/
theorem exists_kpBlockTwist_traceCoefficients :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := D.t2Space
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel σ.Extension
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    τ.obj.IsAdmissible → ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure]
      (f : SchwartzBruhat σ.Extension),
      ∃ c : (kpParabolicTriple σ D hn B).P →₀ ℂ, ∀ (u : ℂˣ →* ℂˣ) (h : (I u).obj.IsAdmissible),
        Character.distribution μ (I u).obj.representation h f =
          Finsupp.linearCombination ℂ (fun p => (u (kpParabolicBlockPower σ D hn B a p) : ℂ)) c := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := D.t2Space
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro ha μ _ f
  let T := kpParabolicTriple σ D hn B
  let : CompactSpace (LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  let ρ := kpInducingRepresentation σ D hn B τ.obj
  obtain ⟨c, hc⟩ := exists_induced_distribution_twistCoefficients μ T.P T.closed_P ρ
    (isAdmissible_kpInducingRepresentation σ D hn B τ.obj ha) f
  refine ⟨c, ?_⟩
  intro u
  let χ := kpParabolicBlockPower σ D hn B a
  let ρ' := kpInducingRepresentation σ D hn B (X u).obj
  change ∀ h : IsAdmissible (smoothInduced T.P ρ'),
    Character.distribution μ (smoothInduced T.P ρ') h f = _
  have he : ρ' = twist (u.comp χ) ρ := kpInducingRepresentation_composedPower σ D hn B ε τ a u
  rw [he]
  apply hc (u.comp χ)
  intro C hC x hx
  exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,
    show χ x = 1 from MonoidHom.mem_ker.mp (kpParabolicBlockPower_compact σ D hn B a C hC hx),
    map_one])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Temperedness along unitary postcompositions forces trace vanishing along
all postcompositions, including the original block power twist. -/
theorem KPTemperedTraceVanishing.blockTwist :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := D.t2Space
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel σ.Extension
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    τ.obj.IsAdmissible → ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure]
      (f : SchwartzBruhat σ.Extension),
      KPTemperedTraceVanishing μ f →
      (∀ u : ℂˣ →* ℂˣ, (∀ z, ‖(u z : ℂ)‖ = 1) →
        let Q := σ.Extension ⧸ Subgroup.center σ.Extension
        letI : MeasurableSpace Q := borel Q
        ∀ (ν : Measure Q) [ν.IsHaarMeasure], IsTemperedModCenter (I u).obj.representation ν) →
      ∀ (u : ℂˣ →* ℂˣ) (h : (I u).obj.IsAdmissible),
        Character.distribution μ (I u).obj.representation h f = 0 := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := D.t2Space
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro ha μ _ f ht hp u h
  obtain ⟨c, hc⟩ := exists_kpBlockTwist_traceCoefficients σ D hn B ε τ a ha μ f
  rw [hc u h]
  refine linearCombination_eq_zero_of_unitary (kpParabolicBlockPower σ D hn B a) c ?_
    (fun z => (u z : ℂ))
  intro v
  let w := Circle.toUnits.comp v
  have hw : (X w).obj.IsAdmissible :=
    (isAdmissible_twist_iff (w.comp (coveredLeviBlockRealPowerCharacter B σ a)) τ.obj.representation
      (isOpen_ker_composedPower B σ D a w)).mpr ha
  have hadm := isAdmissible_kpNormalizedInduction σ D hn B ε (X w) hw
  exact (hc w hadm).symm.trans (ht.tempered _ hadm (hp w (fun z => Circle.norm_coe _)))

end Langlands.KazhdanPatterson
