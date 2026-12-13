import Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeIntegralsFromIntegral
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction

/-! # Central matching from the pullback along the corrected star map -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open JacquetLanglands (IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- A pointwise identity on regular powers implies the orbital identity by
conjugation covariance of the star map. -/
theorem kpHeckeIntegralIdentity_of_pointwise (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (f : GeneralLinear r F → ℂ) (ft : (κ.pointwiseMul (determinantTwist H c)).Extension → ℂ)
    (h : ∀ y : GeneralLinear r F, IsRegularSemisimple (y ^ n) →
      (kpWeylDiscriminantFactor (y ^ n) : ℂ) * ft (kpTwistedStarMap hn κ H c y) =
        (kpWeylDiscriminantFactor y : ℂ) * f y)
    (x : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n)) :
    KPHeckeIntegralIdentity (κ.pointwiseMul (determinantTwist H c)) f ft x
      (kpTwistedStarMap hn κ H c x) := by
  intro ν _ _
  unfold coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  let g := Quotient.out q
  have hq : twistedOrbitFunction (MonoidHom.id _) x f q = f (g⁻¹ * x * g) := by
    exact congrArg (twistedOrbitFunction (MonoidHom.id _) x f) (Quotient.out_eq q).symm
  have he : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
    simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
  have hr : IsRegularSemisimple ((g⁻¹ * x * g) ^ n) := by
    rw [he]
    exact BaseChange.isRegularSemisimple_conj hx g
  have hh := h _ hr
  rw [he, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj,
    kpTwistedStarMap_conj] at hh
  dsimp only
  rw [hq]
  exact hh

/-- A test function on the cover supported on determinant powers matches any linear
function with the indicated discriminant-weighted values on the regular-power locus.
The measure on the covering centre is independent of the functions and characters. -/
def KPStarPullbackMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
        IsOpen (ω.ker : Set Fˣ) → ∀ (f : GeneralLinear r F → ℂ) (ft : σ.Extension → ℂ),
        Continuous ft → HasCompactSupport ft → (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        (∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
          (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
            (∑ a : rootsOfUnity n F, ft (inl σ a * kpTwistedStarMap hn κ H c x) * (ε.val a : ℂ)) =
          (kpWeylDiscriminantFactor x : ℂ) * f x) →
        AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft

theorem kpStarPullbackMatching : KPStarPullbackMatchingStatement := by
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH σ hσ D
  let := D.topology
  intro _ _ _ _ μ _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : TopologicalSpace (rootsOfUnity n F) := ⊥
  have : DiscreteTopology (rootsOfUnity n F) := ⟨rfl⟩
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  let β := coefficientScalarPower σ H c hA hσ
  obtain ⟨ν, hν, hμ⟩ := kpCoefficientScalarMeasure hr hn σ H c hA hσ D μ
  refine ⟨ν, hν, ?_⟩
  intro ε ω hω f ft hc hk hs h η hε hη
  have hsk := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  have ho := isOpen_ker_of_scalarPowerLift_compatibility σ hA (ωt := η)
    (fun z => hη z _) D hr hn hω
  have hcont := continuous_of_isOpen_ker_units η ho
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x hx
  let X := kpTwistedStarMap hn κ H c x
  let φ : Subgroup.center σ.Extension → ℂ := fun z => ft (z.val * X) * (η z : ℂ)
  have hφ : Continuous φ :=
    (hc.comp (continuous_subtype_val.mul continuous_const)).mul (Units.continuous_val.comp hcont)
  have hZ : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have he : Topology.IsClosedEmbedding (fun z : Subgroup.center σ.Extension => z.val * X) :=
    (Homeomorph.mulRight X).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  have hφk : HasCompactSupport φ :=
    (hk.comp_isClosedEmbedding he).mul_right (f' := fun z => (η z : ℂ))
  have hφs (z : Subgroup.center σ.Extension) (hz : z ∉ β.range) : φ z = 0 := by
    suffices ht : ft (z.val * X) = 0 by simp [φ, ht]
    by_contra ht
    have hX : X ∈ determinantPowerPreimage σ n := by
      change projection σ (kpTwistedStarMap hn κ H c x) ∈ determinantPowerSubgroup n r F
      rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup]
      exact ⟨_, (map_pow _ _ _).symm⟩
    have hz' := (determinantPowerPreimage σ n).mul_mem_cancel_right hX |>.mp (hs _ ht)
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hσ hr hsk hn hA
      hrad z.property hz'
    apply hz
    refine ⟨(z.val.left, b), Subtype.ext ?_⟩
    change inl σ z.val.left * scalarPowerLift σ n b = z.val
    rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
  change _ * (∫ z, φ z ∂ν) = _ * glCentralAverage μ ω f x
  rw [hμ φ hφ hφk hφs, glCentralAverage, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hp : (scalar z * x) ^ n = scalar (z ^ n) * x ^ n := by
    have hcomm : Commute (scalar z) x := Matrix.GeneralLinearGroup.scalar_commute z x
    rw [hcomm.mul_pow, map_pow]
  have hrz : IsRegularSemisimple ((scalar z * x) ^ n) := by
    rw [hp]
    exact BaseChange.isRegularSemisimple_scalar_mul hx _
  have hstar : kpTwistedStarMap hn κ H c (scalar z * x) = scalarPowerLift σ n z * X := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact kpTwistedStarMap_scalar_mul_of_even hn heven hζ κ H c hA hH hsk hσ z x
        (kpStarSignScalarLaw_of_regular_pow x heven hx z)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn hodd κ H c hA hσ z x
  have hz (a : rootsOfUnity n F) : φ (β (a, z)) =
      ft (inl σ a * kpTwistedStarMap hn κ H c (scalar z * x)) * (ε.val a : ℂ) * (ω z : ℂ) := by
    let u : Subgroup.center σ.Extension := ⟨inl σ a, σ.inl_mem_center a⟩
    let w : Subgroup.center σ.Extension := ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩
    change ft (inl σ a * scalarPowerLift σ n z * X) * (η (u * w) : ℂ) = _
    rw [map_mul, show η u = ε.val a from hε a, show η w = ω z from hη z _,
      Units.val_mul, hstar, mul_assoc, mul_assoc]
  have hh := h _ hrz
  rw [hp, kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul,
    kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul] at hh
  change _ * (∑ a, φ (β (a, z))) = _ * (f (scalar z * x) * (ω z : ℂ))
  simp_rw [hz]
  rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
  exact congrArg (fun w : ℂ => w * (ω z : ℂ)) hh

end Langlands.KazhdanPatterson
