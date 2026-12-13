import Langlands.Covering.KazhdanPatterson.KPStarSignCommuting
import Langlands.BaseChange.CompactJacquetSlopePartition

/-! # Continuity of the corrected star map on regular powers -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands QuotientIntegration Filter HarmonicAnalysis MeasureTheory
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The quadratic star sign is locally constant at matrices having a regular
semisimple positive even power. -/
theorem kpStarSign_eventually [CharZero F] (hn : n ≠ 0) (he : Even n)
    {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n)) :
    ∀ᶠ y in 𝓝 x, kpStarSign y = kpStarSign x := by
  have hr := kpRegular_of_regular_pow hx
  let T : WeylTorus F r := ⟨glCentralizer x, x, hr, rfl⟩
  have hm : x ∈ T.val := by
    change x ∈ glCentralizer x
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  let t : T.regularPoints := ⟨⟨x, hm⟩, hr⟩
  let p := (leftQuotientMap T.val 1, t)
  have hp : T.ordinaryOrbitMap p = x := by
    rw [show p = (leftQuotientMap T.val 1, t) from rfl, T.ordinaryOrbitMap_mk, inv_one,
      one_mul, mul_one]
  have hopen : 𝓝 x ≤ Filter.map T.ordinaryOrbitMap (𝓝 p) :=
    hp ▸ T.isOpenMap_ordinaryOrbitMap.nhds_le p
  apply Eventually.filter_mono hopen
  rw [eventually_map]
  let f : LeftQuotient T.val × T.regularPoints → GeneralLinear r F := fun q => q.2.val.val
  have hf : Continuous f := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hc (q) : Commute x (f q) := by
    have h : f q ∈ glCentralizer x := q.2.val.property
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at h
    exact (show Commute (f q) x from h).symm
  filter_upwards [kpStarSignCommuting hn he x hx f (hf.tendsto p) (fun q => q.2.property) hc]
    with q hq
  refine Eq.trans ?_ hq
  obtain ⟨q, s⟩ := q
  induction q using Quotient.inductionOn with
  | h g => exact kpStarSign_conj g s.val.val

/-- Determinant corrections are locally constant since the pairing factors through
power classes in both arguments. -/
theorem kpDeterminantStarCorrection_eventually (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) :
    ∀ᶠ y in 𝓝 x, kpDeterminantStarCorrection H c y = kpDeterminantStarCorrection H c x := by
  have hone : ∀ᶠ a : Fˣ in 𝓝 1, ∃ b, b ^ n = a := by
    rw [← localFieldPowerMapOpenAtOne_units n hn]
    change ∀ᶠ a : Fˣ in 𝓝 1, ∃ b, b ^ n = a ^ n
    exact Eventually.of_forall fun a => ⟨a, rfl⟩
  have hd : Continuous (determinant : GeneralLinear r F → Fˣ) :=
    (GeneralLinear.determinantContinuous (R := F)).continuous
  have ht : Tendsto (fun y => determinant y / determinant x) (𝓝 x) (𝓝 1) := by
    simpa only [div_self'] using (hd.div_const (determinant x)).tendsto x
  filter_upwards [ht.eventually hone] with y hy
  obtain ⟨b, hb⟩ := hy
  have he : determinant y = b ^ n * determinant x := by rw [hb, div_mul_cancel]
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  unfold kpDeterminantStarCorrection
  rw [he, map_mul H, map_pow H, MonoidHom.mul_apply, MonoidHom.pow_apply, hA, one_mul,
    map_mul, map_pow, hA, one_mul]

/-- The corrected star map is continuous at every element with regular semisimple
power, in the local splitting topology. -/
def KPRegularStarContinuityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))),
    letI := D.topology
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) → ContinuousAt (kpTwistedStarMap hn κ H c) x

theorem kpRegularStarContinuity : KPRegularStarContinuityStatement := by
  intro F _ _ _ _ _ r n hn κ H c D
  let := D.topology
  have := D.isTopologicalGroup
  intro x hx
  rcases Nat.even_or_odd n with he | ho
  · let σ := κ.pointwiseMul (determinantTwist H c)
    have hn' : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
    have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
    have hp := continuous_kpNthPowerLift σ D hA
    let a := inl σ (kpDeterminantStarCorrection H c x)
    let b := inl σ (kpSignRootOfUnity he (kpStarSign x))
    have hc : Continuous (fun y => a * (b * kpNthPowerLift σ n y)) :=
      continuous_const.mul (continuous_const.mul hp)
    apply (hc.continuousAt (x := x)).congr
    filter_upwards [kpStarSign_eventually hn' he hx, kpDeterminantStarCorrection_eventually hn H c x]
      with y h1 h2
    rw [kpTwistedStarMap, h2, kpStarMap, dite_eq_left he, h1]
  · exact (continuous_kpTwistedStarMap_of_odd hn κ H c D ho).continuousAt

/-- The pullback construction of matching Schwartz–Bruhat functions works in all
positive degrees in characteristic zero. -/
theorem kpRegularStarPullbackTest [CharZero F] [NeZero n] [Fintype (rootsOfUnity n F)]
    (hr : 0 < r) (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center τ.Extension)]
      [BorelSpace (Subgroup.center τ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center τ.Extension), ν.IsHaarMeasure ∧
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat τ.Extension),
        (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
        ∃ f : SchwartzBruhat (GeneralLinear r F),
          (∀ x, f x = kpStarPullback hn κ H c ε ft x) ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft := by
  intro τ hτ D
  let := D.topology
  intro _ _ _ _ μ _
  exact kpStarPullbackTest hr hn hζ κ H c hH hτ D (Or.inr (kpRegularStarContinuity hn κ H c D)) μ

end Langlands.KazhdanPatterson
