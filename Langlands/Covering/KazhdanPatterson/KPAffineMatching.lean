import Langlands.Covering.KazhdanPatterson.KPAffinePowerTest
import Langlands.Covering.KazhdanPatterson.KPAffineCoverTest
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.Covering.KazhdanPatterson.KPStarPullbackMatching

/-! # Matching of the affine elliptic supercusp tests -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange LocalField KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_inl)
attribute [local instance] trivialCoefficientAction
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one valuation_two_eq_one_of_even
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
local notation "G" => GeneralLinear (m+1) F

private theorem affine_det (hn : (n : Residue F) ≠ 0) {x : G} (hx : x ∈ iwahoriRadical m) :
    ∃ a : Fˣ, a ^ n = determinant x := by
  obtain ⟨y, _, he⟩ := (kpAffineTamePower hn m).surjOn hx
  change y ^ n = x at he
  exact ⟨determinant y, by rw [← map_pow, he]⟩

namespace kpAffinePullback
variable [CharZero F] [NeZero n] {hn : (n : F) ≠ 0}
  {K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
local notation "σ" => K.pointwiseMul (determinantTwist H c)

omit [NeZero n] in
private theorem star_eq (habs : residueNormalizedAbsoluteValue F (n : F) = 1)
    {x : G} (hx : x ∈ iwahoriRadical m) (hr : IsRegularSemisimple (x ^ n)) :
    kpTwistedStarMap hn K H c x = kpNthPowerLift σ n x := by
  have hv := valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one hv
  obtain ⟨a,ha⟩ := affine_det hk hx
  have hH : H (determinant x) (determinant x) = 1 := by
    rw [← ha, map_pow]
    exact Subtype.ext (H (a ^ n) a).property
  rw [kpTwistedStarMap, kpDeterminantStarCorrection, hH, one_zpow, map_one, one_mul, kpStarMap]
  by_cases he : Even n
  · have hg := kpStarSign_eq_one_of_tendsto_coprime x (valuation_two_eq_one_of_even he hv)
      he (kpAffine_coprime hk hx) hr
    rw [dite_eq_left he]
    change inl σ (kpSignRootOfUnity he (kpStarSign x)) * kpNthPowerLift σ n x = _
    rw [hg, map_one, map_one, one_mul]
  · rw [dite_eq_right he]

variable {hζ : (primitiveRoots n F).Nonempty}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hdiag : ∀ t u : Fin (m+1) → Fˣ, (K.pointwiseMul (determinantTwist H c)) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (habs : residueNormalizedAbsoluteValue F (n : F) = 1)
  {S : Subgroup (K.pointwiseMul (determinantTwist H c)).Extension} (hs : S.map (projection (K.pointwiseMul (determinantTwist H c))) = iwahoriRadical m)
  [Fintype (Residue F)] {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {χ : MulChar (Residue F) ℂ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1)
include hH hdiag habs hs hϖ hψ hχ in
private theorem star_mem {x : G} (hr : IsRegularSemisimple (x ^ n))
    (hx : kpAffineEllipticTest m ϖ ψ χ (x ^ n) ≠ 0) :
    kpTwistedStarMap hn K H c x ∈ S ∧ kpWeylDiscriminantFactor (x ^ n) = kpWeylDiscriminantFactor x := by
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  obtain ⟨a, ha⟩ := kpAffinePowerTest.exists_translate hζ hk hϖ hψ hχ hx
  have hA (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  have hr' : IsRegularSemisimple ((scalar a.val * x) ^ n) := by rw [kpAffine_scalar_pow]; exact hr
  constructor
  · rw [← kpStar_scalar_root hζ hn hA K H c hH hdiag x hr a, star_eq habs ha hr']
    rw [← hs] at ha
    obtain ⟨y,hy,hy'⟩ := ha
    rw [← hy', ← pow_eq_kpNthPowerLift σ hA]
    exact pow_mem hy n
  · have he := kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime _ habs (kpAffine_coprime hk ha) hr'
    rw [kpAffine_scalar_pow, kpWeylDiscriminantFactor, kpWeylDiscriminantFactor,
      weylDiscriminant_scalar_mul] at he
    exact he

variable [Fintype (rootsOfUnity n F)] [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  [IsTopologicalGroup (K.pointwiseMul (determinantTwist H c)).Extension]
  {ho : IsOpen (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)} {hc : IsCompact (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)} {hp : Continuous (projection (K.pointwiseMul (determinantTwist H c)))}

include hH hdiag habs hs hϖ hψ hχ in
theorem pointwise (hi : Set.InjOn (projection σ) S) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (x : G) (hr : IsRegularSemisimple (x ^ n)) :
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
      (∑ a : rootsOfUnity n F, kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ)
        (inl σ a * kpTwistedStarMap hn K H c x) * (ε.val a : ℂ)) =
      (kpWeylDiscriminantFactor x : ℂ) * kpAffinePowerTest m n ϖ ψ χ x := by
  classical
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  rw [kpAffinePowerTest.value hζ hk hϖ hψ hχ]
  by_cases hx : kpAffineEllipticTest m ϖ ψ χ (x ^ n) = 0
  · rw [hx, mul_zero]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : inl σ a * kpTwistedStarMap hn K H c x ∈ S
    · rw [of_mem ha, map_mul, projection_inl, one_mul, projection_kpTwistedStarMap, hx, zero_mul]
    · rw [of_notMem ha, zero_mul]
  obtain ⟨hm,hw⟩ := star_mem (hn := hn) hH hdiag habs hs hϖ hψ hχ hr hx
  rw [hw, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [map_one, one_mul, of_mem hm, projection_kpTwistedStarMap, map_one, Units.val_one, mul_one]
  intro a _ ha
  have hm' : inl σ a * kpTwistedStarMap hn K H c x ∉ S := by
    intro h
    have he := hi h hm (by rw [map_mul, projection_inl, one_mul])
    have he' : inl σ a = 1 := mul_right_cancel (he.trans (one_mul _).symm)
    exact ha (inl_injective σ (he'.trans (map_one _).symm))
  rw [of_notMem hm', zero_mul]

end kpAffinePullback

/-- At a tame place, the affine power test matches the affine test lifted
along any compact open splitting over the Iwahori radical. -/
def KPAffineMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)] [Fintype (Residue F)]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹ →
    let σ := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ (S : Subgroup σ.Extension) (ho : IsOpen (S : Set σ.Extension))
        (hc : IsCompact (S : Set σ.Extension)),
        S.map (projection σ) = iwahoriRadical m → Set.InjOn (projection σ) S →
        ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
        IsOpen (ω.ker : Set Fˣ) →
        ∀ (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ) (χ : MulChar (Residue F) ℂ),
        Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → χ ≠ 1 →
        AreKPCentralAverageMatching hn K H c ε μ ν ω (kpAffinePowerTest m n ϖ ψ χ)
          (kpAffinePullback S ho hc D.continuous_projection (kpAffineEllipticTest m ϖ ψ χ))

theorem kpAffineMatching : KPAffineMatchingStatement := by
  intro F _ _ _ _ _ m n _ _ _ hn hζ K H c hH σ hdiag habs D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ _ _ μ _
  obtain ⟨ν, hν, hmatch⟩ := kpStarPullbackMatching (Nat.succ_pos m) hn hζ K H c hH hdiag D μ
  refine ⟨ν, hν, ?_⟩
  intro S ho hc hs hi ε ω hω ϖ ψ χ hϖ hψ hχ
  let ft := kpAffinePullback S ho hc D.continuous_projection (kpAffineEllipticTest m ϖ ψ χ)
  refine hmatch ε ω hω _ ft ft.continuous ft.hasCompactSupport ?_
    (kpAffinePullback.pointwise hH hdiag habs hs hϖ hψ hχ hi ε)
  intro y hy
  have h : y ∈ S := Classical.byContradiction fun hz => hy (kpAffinePullback.of_notMem hz _)
  have hiw : projection σ y ∈ iwahoriRadical m := by
    rw [← hs]
    exact Subgroup.mem_map_of_mem _ h
  exact affine_det (residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)) hiw

end Langlands.KazhdanPatterson
