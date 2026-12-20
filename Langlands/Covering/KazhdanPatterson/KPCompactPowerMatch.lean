import Langlands.Covering.KazhdanPatterson.KPAffineGenericMatch
import Langlands.Covering.KazhdanPatterson.KPCompactCharacterTrace

/-! # Tame orbital matching for powers of compact characters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange LocalField KTheory Hecke TraceFormula QuotientIntegration
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_inl sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private unique_translate from Langlands.Covering.KazhdanPatterson.KPAffinePowerTest
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
local notation "G" => GeneralLinear (m+1) F
open private tame_bijOn coprime_of_residue from Langlands.Covering.KazhdanPatterson.KPAffineTamePower
open private kpAffineRootSum.scalar_root from Langlands.Covering.KazhdanPatterson.KPAffineGenericMatch
open CharZeroLocalField

namespace EllipticTrace

def rootSum (n : ℕ) [Fintype (rootsOfUnity n F)] (l : SchwartzBruhat G) : SchwartzBruhat G :=
  ∑ a : rootsOfUnity n F, TestFunction.leftTranslate (scalar a.val)⁻¹ l

variable [Fintype (rootsOfUnity n F)] {f l : SchwartzBruhat (GeneralLinear (m+1) F)}

theorem rootSum_apply (x : G) : rootSum n l x = ∑ a : rootsOfUnity n F, l (scalar a.val * x) := by
  simp only [rootSum, Submodule.coe_sum, Finset.sum_apply, TestFunction.leftTranslate_apply, inv_inv]

theorem rootSum_cusp (hl : HasVanishingConstantTerms (l : G → ℂ)) :
    HasVanishingConstantTerms ⇑(rootSum n l) := by
  rw [show ⇑(rootSum n l) = _ from funext (rootSum_apply (n := n) (l := l))]
  exact hasVanishingConstantTerms_sum Finset.univ _ (fun a _ => hl.comp_mul_left (scalar a.val))

theorem cusp_vanishing [CharZero F] (hf : HasVanishingConstantTerms (f : G → ℂ)) :
    HasVanishingNonEllipticOrbitalIntegrals f := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  apply hasVanishingNonEllipticOrbitalIntegrals_of_compatible Measure.haar
  exact cuspFormOrbitalVanishing F (m+1) (Nat.succ_pos m) Measure.haar _ hf

omit [Fintype (rootsOfUnity n F)] in
theorem power_value (hk : (n : Residue F) ≠ 0) {J : Subgroup G}
    (hj : IsCompact (J : Set G)) (hs : J ≤ iwahoriRadical m)
    (hf : IsKPCharacterTest J f) (hl : IsKPCharacterTest J l) (he : ∀ x ∈ J, l x = f x ^ n)
    {x : G} (hx : x ∈ iwahoriRadical m) : l x = f (x ^ n) := by
  by_cases h : x ∈ J
  · rw [he x h]
    suffices hp : ∀ j : ℕ, f (x ^ j) = f x ^ j from (hp n).symm
    intro j
    induction j with
    | zero => rw [pow_zero,pow_zero,hf.1]
    | succ j ih => rw [pow_succ',hf.2.2 x h,ih,pow_succ']
  rw [hl.2.1 _ h]
  symm
  apply hf.2.1
  intro hp
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hk Nat.cast_zero)
  obtain ⟨y,hy,heq⟩ := (tame_bijOn J hj hn (residueChar_prime F).pos (coprime_of_residue hk)
    (fun _ hg => kpAffine_tendsto (hs hg))).surjOn hp
  have hxy : y = x := (kpAffineTamePower hk m).injOn (hs hy) hx heq
  exact h (hxy ▸ hy)

private theorem rootSum_elliptic [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hk : (n : Residue F) ≠ 0) (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0)
    (hl : ∀ x, x ∉ iwahoriRadical m → l x = 0)
    (hp : ∀ x ∈ iwahoriRadical m, l x = f (x ^ n)) {x : G} (he : IsRegularElliptic (x ^ n)) :
    rootSum n l x = f (x ^ n) := by
  classical
  rw [rootSum_apply]
  by_cases hg : x ^ n ∈ iwahoriRadical m
  · obtain ⟨a,ha⟩ := kpAffineRootSum.scalar_root hζ hk he hg
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hba =>
      hl _ (fun hb => hba (unique_translate hk hb ha))),hp _ ha,kpAffine_scalar_pow]
  rw [hf _ hg]
  exact Finset.sum_eq_zero fun a _ => hl _ fun ha => hg (kpAffine_scalar_pow a x ▸ pow_mem ha n)

open kpAffinePullback
open private star_eq from Langlands.Covering.KazhdanPatterson.KPAffineMatching

variable [CharZero F] [NeZero n] {hn : (n : F) ≠ 0}
  {K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
variable {hζ : (primitiveRoots n F).Nonempty}
  {S : Subgroup (K.pointwiseMul (determinantTwist H c)).Extension}
  [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  [IsTopologicalGroup (K.pointwiseMul (determinantTwist H c)).Extension]
  {ho : IsOpen (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)}
  {hc : IsCompact (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)}
  {hp : Continuous (projection (K.pointwiseMul (determinantTwist H c)))}

private theorem pointwise
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (habs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0) (hl : ∀ x, x ∉ iwahoriRadical m → l x = 0)
    (hpow : ∀ x ∈ iwahoriRadical m, l x = f (x ^ n)) (hi : Set.InjOn (projection σ) S)
    (hs' : ∀ y, y ∈ S ↔ ∃ z : (σ).Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (x : G) (he : IsRegularElliptic (x ^ n)) :
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
      (∑ a : rootsOfUnity n F, kpAffinePullback S ho hc hp f
        (inl σ a * kpTwistedStarMap hn K H c x) * (ε.val a : ℂ)) =
      (kpWeylDiscriminantFactor x : ℂ) * rootSum n l x := by
  classical
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  rw [rootSum_elliptic hζ hk hf hl hpow he]
  by_cases hg : x ^ n ∈ iwahoriRadical m
  case neg =>
    have hx := hf _ hg
    rw [hx, mul_zero]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : inl σ a * kpTwistedStarMap hn K H c x ∈ S
    · rw [of_mem ha, map_mul, projection_inl, one_mul, projection_kpTwistedStarMap, hx, zero_mul]
    · rw [of_notMem ha, zero_mul]
  obtain ⟨a, ha⟩ := kpAffineRootSum.scalar_root hζ hk he hg
  have hA (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  have hr' : IsRegularSemisimple ((scalar a.val * x) ^ n) := by rw [kpAffine_scalar_pow]; exact he.1
  have hm : kpTwistedStarMap hn K H c x ∈ S := by
    rw [← kpStar_scalar_root hζ hn hA K H c hH hdiag x he.1 a, star_eq habs ha hr']
    exact (hs' _).mpr ⟨sectionMap σ (scalar a.val * x),
      by rw [NormalizedTwoCocycle.Extension.projection_sectionMap]; exact ha, rfl⟩
  have hw := kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime _ habs (kpAffine_coprime hk ha) hr'
  rw [kpAffine_scalar_pow, kpWeylDiscriminantFactor, kpWeylDiscriminantFactor,
    weylDiscriminant_scalar_mul] at hw
  rw [show kpWeylDiscriminantFactor (x ^ n) = kpWeylDiscriminantFactor x from hw,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [map_one, one_mul, of_mem hm, projection_kpTwistedStarMap, map_one, Units.val_one, mul_one]
  intro b _ hb
  have hm' : inl σ b * kpTwistedStarMap hn K H c x ∉ S := by
    intro h
    have hu := hi h hm (by rw [map_mul, projection_inl, one_mul])
    have hu' : inl σ b = 1 := mul_right_cancel (hu.trans (one_mul _).symm)
    exact hb (inl_injective σ (hu'.trans (map_one _).symm))
  rw [of_notMem hm', zero_mul]

omit [NeZero n] [CharZero F] in
private theorem nonelliptic (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0)
    (hvf : HasVanishingNonEllipticOrbitalIntegrals f) (hk : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ z : (σ).Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (x : G)
    (hx : IsRegularSemisimple (x ^ n)) (he : ¬ IsRegularElliptic (x ^ n))
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : ν.Regular)
    (hinv : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    coverOrbitalIntegral σ x (kpTwistedStarMap hn K H c x) ν (fun y =>
      ∑ a, kpAffinePullback S ho hc hp f (inl σ a * y) * (ε.val a : ℂ)) = 0 := by
  let e := (glCentralizer_pow_of_regular hx).symm
  have hv := hvf _ hx he (transportOrbitalMeasure e ν)
    (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hinv)
  obtain ⟨b,hb⟩ := orbit_sum (ho := ho) (hc := hc) (hp := hp) (f := f)
    hk hs' hf (kpTwistedStarMap hn K H c x)
    (fun a => (ε.val a : ℂ))
  rw [← coverOrbitalIntegral_transport σ e, coverOrbitalIntegral]
  rw [orbital_out] at hv
  simp_rw [hb, NormalizedTwoCocycle.Extension.projection_sectionMap, projection_kpTwistedStarMap]
  rw [integral_const_mul, hv, mul_zero]

end EllipticTrace
open EllipticTrace

def KPCompactPowerMatchStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹ →
    let σ := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
      {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
      {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)},
    Set.InjOn (projection σ) S →
    (∀ y, y ∈ S ↔ ∃ z : σ.Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y) →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {J : Subgroup (GeneralLinear (m+1) F)} {f l : SchwartzBruhat (GeneralLinear (m+1) F)},
    IsCompact (J : Set (GeneralLinear (m+1) F)) → J ≤ iwahoriRadical m →
    IsKPCharacterTest J f → IsKPCharacterTest J l → (∀ x ∈ J, l x = f x ^ n) →
    HasVanishingConstantTerms ⇑f → HasVanishingConstantTerms ⇑l →
    KPStarOrbitalMatch hn K H c (rootSum n l) (fun y =>
      ∑ a, kpAffinePullback S ho hc hp f (inl σ a * y) * (ε.val a : ℂ))

theorem kpCompactPowerMatch : KPCompactPowerMatchStatement := by
  intro F _ _ _ _ _ m n _ _ hn hζ K H c hH σ hdiag habs _ _ S ho hc hp hi hs' ε J f l hj hs hf hl heq hvf hvl x hx ν hν hinv
  have hk := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hfo (g) (hg : g ∉ iwahoriRadical m) := hf.2.1 g (fun h => hg (hs h))
  have hlo (g) (hg : g ∉ iwahoriRadical m) := hl.2.1 g (fun h => hg (hs h))
  by_cases he : IsRegularElliptic (x ^ n)
  · rw [orbital_out, coverOrbitalIntegral, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    let g := Quotient.out q
    have hpow : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
      simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
    have he' : IsRegularElliptic ((g⁻¹ * x * g) ^ n) := by
      rw [hpow, BaseChange.isRegularElliptic_conj_iff]; exact he
    have h := EllipticTrace.pointwise (ho := ho) (hc := hc) (hp := hp) (hn := hn) hH hdiag habs hfo hlo
      (fun _ => power_value hk hj hs hf hl heq) hi hs' ε _ he'
    rw [hpow, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj, kpTwistedStarMap_conj] at h
    exact h
  have hne : ¬ IsRegularElliptic x := fun h => he (kpTrace_elliptic_power h hx)
  rw [EllipticTrace.nonelliptic hfo (cusp_vanishing hvf) hk hs' ε x hx he ν hν hinv,
    cusp_vanishing (rootSum_cusp hvl) x (kpRegular_of_regular_pow hx) hne ν hν hinv,
    mul_zero, mul_zero]

#check KPCompactPowerMatchStatement
end Langlands.KazhdanPatterson
