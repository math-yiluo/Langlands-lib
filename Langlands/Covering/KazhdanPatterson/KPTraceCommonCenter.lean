import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Unitary.Twist

/-! # A common covering central character in trace comparisons -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection inl_mul_sectionMap)
open Classification (HasScalarCharacter)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

/-- A twist trivial on a set preserves the distribution on tests supported there. -/
theorem kpTrace_twist_on_support {G V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]
    (ν : Measure G) [ν.IsHaarMeasure] (ρ : Representation ℂ G V) (ha : IsAdmissible ρ)
    (χ : G →* ℂˣ) (ho : IsOpen (χ.ker : Set G)) (ht : IsAdmissible (twist χ ρ))
    (ft : SchwartzBruhat G) (hf : ∀ g, ft g ≠ 0 → χ g = 1) :
    Character.distribution ν (twist χ ρ) ht ft = Character.distribution ν ρ ha ft := by
  have hloc : IsLocallyConstant fun x : G => (χ x : ℂ) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (χ.ker : Set G),
      ho.preimage (continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · simp
    · have h : χ (x⁻¹ * y) = 1 := hy
      rw [map_mul, map_inv, inv_mul_eq_one] at h
      rw [h]
  rw [Character.distribution_twist_weightedTest ν ρ ha χ hloc ht ft]
  congr 1
  apply Hecke.TestFunction.ext
  intro g
  rw [Character.weightedTest_apply]
  by_cases hg : ft g = 0
  · rw [hg, mul_zero]
  · rw [hf g hg, Units.val_one, one_mul]

set_option maxHeartbeats 1000000 in
/-- Before isolating a single lift, each genuine term with the correct
scalar-power action can acquire the same full central character while
retaining its traces on the determinant-power locus. -/
def KPTraceCommonCenterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ), 0 < r → ∀ (n : ℕ) [NeZero n] (_hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let G := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    (∀ a b, H b a = (H a b)⁻¹) → (∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) →
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ωt : center G.Extension →* ℂˣ),
    (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space F
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V)
      (ha : IsAdmissible ρ), ρ.IsIrreducible →
    (∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) →
    (∀ (a : Fˣ) (v : V), ρ (scalarPowerLift G n a) v =
      (ωt ⟨_, scalarPowerLift_mem_center G n hA a⟩ : ℂ) • v) →
    ∃ (ρ' : Representation ℂ G.Extension V) (ha' : IsAdmissible ρ'),
      ρ'.IsIrreducible ∧ HasScalarCharacter ρ' (center G.Extension).subtype ωt ∧
      (∀ a v, ρ' (inl G a) v = (ε.val a : ℂ) • v) ∧
      (IsUnitarizable ρ → IsUnitarizable ρ') ∧
      (∀ μ : Measure Q, ∀ [μ.IsHaarMeasure], IsSquareIntegrableModCenter ρ μ →
        IsSquareIntegrableModCenter ρ' μ) ∧
      ∀ [MeasurableSpace G.Extension] [BorelSpace G.Extension] (ν : Measure G.Extension)
        [ν.IsHaarMeasure] (ft : SchwartzBruhat G.Extension),
        (∀ g, ft g ≠ 0 → g ∈ determinantPowerPreimage G n) →
        Character.distribution ν ρ' ha' ft = Character.distribution ν ρ ha ft

set_option maxHeartbeats 1000000 in
theorem kpTraceCommonCenter : KPTraceCommonCenterStatement := by
  intro F _ _ _ _ r hr n _ hn hA K H c G hG hsk hrAd D ε ωt hε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (G.Extension ⧸ center G.Extension) := borel _
  have : BorelSpace (G.Extension ⧸ center G.Extension) := ⟨rfl⟩
  dsimp only
  intro V _ _ ρ ha hi hg hp
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter ρ ha hi
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hi
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.Extension)
    ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let B := CuspidalSupport.LeviAdmissibility.oneBlock r hr
  have hagree (z : center G.Extension) (hz : z.val ∈ powerLeviPreimage B n G) :
      (ωt / ω) z = 1 := by
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n G H c hG hr hsk hn hA hrAd
      z.property (powerLeviPreimage_le_determinantPowerPreimage B n G hz)
    let u : center G.Extension := ⟨inl G z.val.left, G.inl_mem_center _⟩
    let w : center G.Extension := ⟨scalarPowerLift G n b, scalarPowerLift_mem_center G n hA b⟩
    have he : z = u * w := by
      apply Subtype.ext
      change z.val = inl G z.val.left * scalarPowerLift G n b
      rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
    have hu : ωt u = ω u := by
      apply Units.ext
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← hω]
      exact (congrArg (fun q : ℂˣ => (q : ℂ) • v) (hε z.val.left)).trans (hg _ v).symm
    have hw : ωt w = ω w := by
      apply Units.ext
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← hω]
      exact (hp b v).symm
    rw [MonoidHom.div_apply, div_eq_one, he, map_mul, map_mul, hu, hw]
  obtain ⟨χ, hχ, hdet⟩ := exists_smoothCharacter_extend_center_of_powerLevi B n G H c hG hr
    hsk hn hA hrAd D (ωt / ω) hagree
  let χ' := χ.toMonoidHom
  have hu (x : G.Extension) : ‖(χ' x : ℂ)‖ = 1 := by
    have he : χ' (x ^ n) = 1 := hdet _ (by
      change determinant (projection G (x ^ n)) ∈ (powMonoidHom (α := Fˣ) n).range
      rw [map_pow, map_pow]
      exact ⟨_, rfl⟩)
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, he, Units.val_one, norm_one]
  have ht := (isAdmissible_twist_iff χ' ρ χ.isOpen_ker).mpr ha
  have hc : HasScalarCharacter (twist χ' ρ) (center G.Extension).subtype ωt := by
    intro z y
    change (χ.toMonoidHom z.val : ℂ) • ρ z.val y = (ωt z : ℂ) • y
    rw [hω, smul_smul, ← Units.val_mul, hχ, MonoidHom.div_apply, div_mul_cancel]
  refine ⟨twist χ' ρ, ht, (isIrreducible_twist_iff χ' ρ).mpr hi, hc, ?_,
    (isUnitarizable_twist_iff χ' hu ρ).mpr, ?_, ?_⟩
  · intro a y
    have h := hc ⟨inl G a, G.inl_mem_center a⟩ y
    rw [hε] at h
    exact h
  · intro μ _ h
    exact isSquareIntegrableModCenter_unitaryTwist χ' χ.isOpen_ker hu μ h
  · intro _ _ ν _ ft hf
    exact kpTrace_twist_on_support ν ρ ha χ' χ.isOpen_ker ht ft (fun g h => hdet g (hf g h))

end Langlands.KazhdanPatterson
