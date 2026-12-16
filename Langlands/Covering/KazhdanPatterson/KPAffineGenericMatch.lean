import Langlands.Covering.KazhdanPatterson.KPAffineMatching
import Langlands.Covering.KazhdanPatterson.KPAffineCoverOrbit
import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits

/-! # Matching a single affine generic character on a tame cover -/

noncomputable section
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
open private affineForm_pow from Langlands.Covering.KazhdanPatterson.KPAffineCoverTest
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
local notation "G" => GeneralLinear (m+1) F

/-- The linear partner of the pullback of a single affine character with weights `r`. -/
def kpAffineRootSum (n : ℕ) [Fintype (rootsOfUnity n F)] (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ)
    (r : Fin (m+1) → Residue F) : SchwartzBruhat G :=
  ∑ a : rootsOfUnity n F, TestFunction.leftTranslate (scalar a.val)⁻¹
    (affineGenericTest ϖ ψ (fun i => (n : Residue F) * r i))

variable [Fintype (rootsOfUnity n F)] {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ}
  {r : Fin (m+1) → Residue F}

namespace kpAffineRootSum

theorem formula (x : G) : kpAffineRootSum n ϖ ψ r x =
    ∑ a : rootsOfUnity n F, testFunction ϖ ψ (fun i => (n : Residue F) * r i) (scalar a.val * x) := by
  simp only [kpAffineRootSum, Submodule.coe_sum, Finset.sum_apply, TestFunction.leftTranslate_apply,
    inv_inv, affineGenericTest_apply]

theorem cusp (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    (hr : ∀ i, r i ≠ 0) (hk : (n : Residue F) ≠ 0) :
    HasVanishingConstantTerms ⇑(kpAffineRootSum n ϖ ψ r) := by
  rw [show ⇑(kpAffineRootSum n ϖ ψ r) = _ from funext (formula (n := n) (ϖ := ϖ) (ψ := ψ) (r := r))]
  exact hasVanishingConstantTerms_sum Finset.univ _ (fun a _ =>
    (hasVanishingConstantTerms_testFunction ψ (fun i => (n : Residue F) * r i) hϖ hψ
      (fun i => mul_ne_zero hk (hr i))).comp_mul_left (scalar a.val))

theorem vanishing [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    (hr : ∀ i, r i ≠ 0) (hk : (n : Residue F) ≠ 0) :
    HasVanishingNonEllipticOrbitalIntegrals (kpAffineRootSum n ϖ ψ r) := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  apply hasVanishingNonEllipticOrbitalIntegrals_of_compatible Measure.haar
  exact cuspFormOrbitalVanishing F (m+1) (Nat.succ_pos m) Measure.haar _ (cusp hϖ hψ hr hk)

omit [Fintype (rootsOfUnity n F)] in
private theorem scalar_root [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hk : (n : Residue F) ≠ 0) {x : G} (he : IsRegularElliptic (x ^ n))
    (hg : x ^ n ∈ iwahoriRadical m) : ∃ a : rootsOfUnity n F, scalar a.val * x ∈ iwahoriRadical m := by
  have hx := kpTrace_elliptic_of_commute he (kpRegular_of_regular_pow he.1)
    ((Commute.refl x).pow_left n)
  obtain ⟨y, hy, hxy⟩ := (kpAffineTamePower hk m).surjOn hg
  obtain ⟨a, ha⟩ := EllipticStar.eq_scalar_mul_of_pow_eq (Nat.succ_pos m) hζ hx he.1 (t := y) hxy
  exact ⟨a, ha ▸ hy⟩

theorem elliptic_value [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hk : (n : Residue F) ≠ 0) (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {x : G} (he : IsRegularElliptic (x ^ n)) :
    kpAffineRootSum n ϖ ψ r x = affineGenericTest ϖ ψ r (x ^ n) := by
  classical
  rw [formula, affineGenericTest_apply]
  by_cases hg : x ^ n ∈ iwahoriRadical m
  · obtain ⟨a, ha⟩ := scalar_root hζ hk he hg
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hba =>
      testFunction_of_not_mem _ _ _ (fun hb => hba (unique_translate hk hb ha))),
      testFunction_of_mem _ _ _ ha, testFunction_of_mem _ _ _ hg,
      ← kpAffine_scalar_pow a x, affineForm_pow ϖ hϖ r ha]
    simp only [affineForm, Finset.mul_sum, mul_assoc]
  rw [testFunction_of_not_mem _ _ _ hg]
  exact Finset.sum_eq_zero fun a _ => testFunction_of_not_mem _ _ _ fun ha =>
    hg (kpAffine_scalar_pow a x ▸ pow_mem ha n)

end kpAffineRootSum

namespace kpAffinePullback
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

set_option maxHeartbeats 800000 in
theorem elliptic_pointwise
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (habs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hi : Set.InjOn (projection σ) S)
    (hs' : ∀ y, y ∈ S ↔ ∃ z : (σ).Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (x : G) (he : IsRegularElliptic (x ^ n)) :
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
      (∑ a : rootsOfUnity n F, kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r)
        (inl σ a * kpTwistedStarMap hn K H c x) * (ε.val a : ℂ)) =
      (kpWeylDiscriminantFactor x : ℂ) * kpAffineRootSum n ϖ ψ r x := by
  classical
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  rw [kpAffineRootSum.elliptic_value hζ hk hϖ he]
  by_cases hg : x ^ n ∈ iwahoriRadical m
  case neg =>
    have hx : affineGenericTest ϖ ψ r (x ^ n) = 0 := testFunction_of_not_mem _ _ _ hg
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

set_option maxHeartbeats 600000 in
omit [NeZero n] in
theorem nonelliptic_sum
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    (hr : ∀ i, r i ≠ 0) (hk : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ z : (σ).Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (x : G)
    (hx : IsRegularSemisimple (x ^ n)) (he : ¬ IsRegularElliptic (x ^ n))
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : ν.Regular)
    (hinv : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    coverOrbitalIntegral σ x (kpTwistedStarMap hn K H c x) ν (fun y =>
      ∑ a, kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) (inl σ a * y) * (ε.val a : ℂ)) = 0 := by
  let e := (glCentralizer_pow_of_regular hx).symm
  have hv := kpAffineGeneric_vanishing hϖ hψ hr _ hx he (transportOrbitalMeasure e ν)
    (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hinv)
  obtain ⟨b,hb⟩ := orbit_sum (ho := ho) (hc := hc) (hp := hp) (f := affineGenericTest ϖ ψ r)
    hk hs' (fun _ => testFunction_of_not_mem ϖ ψ r) (kpTwistedStarMap hn K H c x)
    (fun a => (ε.val a : ℂ))
  rw [← coverOrbitalIntegral_transport σ e, coverOrbitalIntegral]
  rw [orbital_out] at hv
  simp_rw [hb, NormalizedTwoCocycle.Extension.projection_sectionMap, projection_kpTwistedStarMap]
  rw [integral_const_mul, hv, mul_zero]

end kpAffinePullback

/-- The unnormalized coefficient sum of the cover test matches the sum over
scalar roots of unity of the linear test with scaled weights. -/
def KPAffineGenericMatchStatement : Prop :=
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
      {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {r : Fin (m+1) → Residue F},
    Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → (∀ i, r i ≠ 0) →
    KPStarOrbitalMatch hn K H c (kpAffineRootSum n ϖ ψ r) (fun y =>
      ∑ a, kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) (inl σ a * y) * (ε.val a : ℂ))

set_option maxHeartbeats 900000 in
theorem kpAffineGenericMatch : KPAffineGenericMatchStatement := by
  intro F _ _ _ _ _ m n _ _ hn hζ K H c hH σ hdiag habs _ _ S ho hc hp hi hs' ε ϖ ψ r hϖ hψ hr x hx ν hν hinv
  by_cases he : IsRegularElliptic (x ^ n)
  · rw [orbital_out, coverOrbitalIntegral, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    let g := Quotient.out q
    have hpow : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
      simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
    have he' : IsRegularElliptic ((g⁻¹ * x * g) ^ n) := by
      rw [hpow, BaseChange.isRegularElliptic_conj_iff]; exact he
    have h := kpAffinePullback.elliptic_pointwise (ho := ho) (hc := hc) (hp := hp) (hn := hn)
      (r := r) (ψ := ψ) hH hdiag habs hϖ hi hs' ε _ he'
    rw [hpow, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj, kpTwistedStarMap_conj] at h
    exact h
  have hk := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hne : ¬ IsRegularElliptic x := fun h => he (kpTrace_elliptic_power h hx)
  rw [kpAffinePullback.nonelliptic_sum hϖ hψ hr hk hs' ε x hx he ν hν hinv,
    kpAffineRootSum.vanishing hϖ hψ hr hk x (kpRegular_of_regular_pow hx) hne ν hν hinv,
    mul_zero, mul_zero]

#check KPAffineGenericMatchStatement
end Langlands.KazhdanPatterson
