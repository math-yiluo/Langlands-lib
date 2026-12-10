import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalIntegral
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalTwist
import Langlands.Covering.KazhdanPatterson.KPRootSphericalEulerProduct
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell

/-! # Euler factors of the finite-place flat spherical integral -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open _root_.MeasureTheory NumberField IsDedekindDomain KTheory ValuativeRel
open Langlands.GeneralLinear Langlands.Global
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical NNReal RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)
  (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Bᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "hpowᵥ" => kpFinitePlace_rootsOfUnity_pow v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
local notation "qᵥ" => (Sum.inl v : KTheory.NumberFieldPlace K)

private theorem kpFinitePlace_integerSet_eq :
    (FML.ringOfIntegers Fᵥ : Set Fᵥ) =
      (kpNumberFieldIntegralRings qᵥ : Set (placeCompletion K qᵥ)) := by
  ext x
  have hnorm : x ∈ FML.ringOfIntegers Fᵥ ↔ ‖x‖ ≤ 1 := by
    change valuation Fᵥ x ≤ 1 ↔ ‖x‖ ≤ 1
    rw [← (valuation Fᵥ).map_one, ← Valuation.vle_iff_le (valuation Fᵥ),
      finitePlaceCompletion_vle_iff v, norm_one]
  exact hnorm.trans (mem_kpNumberFieldIntegralRings_iff_norm v x).symm

include hv in
private theorem kpFinitePlace_pairing_on_units_iff (a : Fᵥˣ) (j : ℤ) (ha : FML.ord Fᵥ (a : Fᵥ) = j) :
    (∀ b ∈ FML.unitGroup Fᵥ, Hᵥ a b = 1) ↔ (n : ℤ) ∣ j := by
  let ζᵥ := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  let H₀ : Fᵥˣ →* Fᵥˣ →* rootsOfUnity n Fᵥ :=
    @KTheory.hilbertNormResiduePairing Fᵥ _ (finitePlaceLocalArtinCompletionValuativeRel v)
      _ (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v) n _ ζᵥ
  have hpair : Hᵥ = H₀⁻¹ := by
    unfold kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing H₀
    with_reducible_and_instances rfl
  exact @hilbert_forall_unitGroup_eq_one_iff Fᵥ _
    (finitePlaceLocalArtinCompletionValuativeRel v) _
    (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v) n _ ζᵥ Hᵥ (Or.inr hpair)
    (natCast_residue_finitePlaceCompletion_ne_zero v hv) a j ha

private theorem kpFinitePlace_uniformizer_idele_norm_lt_one :
    ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion qᵥ (kpFiniteUniformizer v)) : ℝ≥0) : ℝ) < 1 := by
  have hinc : kpPlaceIdeleInclusion qᵥ (kpFiniteUniformizer v) =
      finiteIdeleInclusion K v
        (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (kpFiniteUniformizer v)) :=
    kpPlaceIdeleInclusion_inl v _
  rw [hinc, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion,
    kpFiniteUniformizer_map, HeckeEulerProduct.norm_uniformizerUnit v]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem norm_kpAdelicPowerCoroot
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) {i j : Fin (m + 1)} (hij : i ≠ j) (x : Ideles K) :
    ‖(ω (kpAdelicPowerCoroot D₀ c hij x) : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (l i - l j)) := by
  let t := (Pi.mulSingle i x * Pi.mulSingle j x⁻¹ : Fin (m + 1) → Ideles K) ^ n
  have ht : kpAdelicCorootCoordinates i j (x ^ n) = t := by
    change _ = (kpCorootTuple i j x) ^ n
    rw [← map_pow]
    funext k
    by_cases hki : k = i
    · subst k
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne hij]
    by_cases hkj : k = j
    · subst k
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, hij.symm]
    simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, hki, hkj]
  have hp : kpNumberFieldAdelicProjection D₀ (kpAdelicPowerCoroot D₀ c hij x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t := by
    exact (kpAdelicCorootLift_projects D₀ hij (x ^ n)).trans
      (congrArg (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)) ht)
  rw [hl _ t hp]
  exact prod_full_rpow_rootPower l hij x

/-- The absolutely convergent local integral on the flat spherical section is a product of
finite Tate quotients for the root characters of the twisted adelic inducing datum. -/
def KPFinitePlaceSphericalEulerIntegralStatement
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (m + 1) → ℝ) : Prop :=
  letI := (Bᵥ).topology
  letI : MeasurableSpace Fᵥ := borel _
  IsKPNormalizedIntegralSplitData Cᵥ Bᵥ hnᵥ →
  P.IsCanonicalTame Cᵥ Bᵥ c →
  P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω →
  IsKPEisensteinExponent D₀ c ω l →
  ∀ (μ : Measure Fᵥ), IsKPPlaceHaar qᵥ μ →
  ∀ (ν : Fin (m + 1) → ℂ) (w : Equiv.Perm (Fin (m + 1))) (a x : (D₀).RestrictedLocalCovers),
    projection Cᵥ (eᵥ (a qᵥ))⁻¹ = permutation (m + 1) Fᵥ w →
    a qᵥ ∈ (D₀).liftedLevel qᵥ → x qᵥ ∈ (D₀).liftedLevel qᵥ →
    (∀ p ∈ permutationInversions (m + 1) w, l p.2 + (ν p.2).re < l p.1 + (ν p.1).re) →
    ∀ f ∈ fixedVectors (P.principalSeries hnᵥ).obj.representation (Bᵥ).lift.range,
      P.scalarValue hnᵥ f 1 = 1 →
      let F := kpIntertwiningLocalFactor D₀ hA ν w a x qᵥ (fun y => P.scalarValue hnᵥ f (eᵥ y))
      let μ₀ := Measure.pi fun _ : permutationInversions (m + 1) w⁻¹ => μ
      let ω' := kpEisensteinTwist D₀ c ν ω
      let χ := kpRootPowerCharacter (kpNumberFieldLocalBruhatCocycle hζ c hc ρ qᵥ)
        (kpNumberFieldPlacePairing hζ qᵥ) c n hA (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff qᵥ)
        (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff ω' v)
      Integrable F μ₀ ∧ (∫ y, F y ∂μ₀) = ∏ p ∈ permutationInversions (m + 1) w,
        kpFiniteSphericalRootFactor v (χ p.1 p.2)

set_option maxHeartbeats 1500000 in
theorem kpFinitePlaceSphericalEulerIntegral
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (m + 1) → ℝ) :
    KPFinitePlaceSphericalEulerIntegralStatement hζ c hc ρ hcoeff hJ s hs v hv P ω l := by
  let := (Bᵥ).topology
  let : MeasurableSpace Fᵥ := borel _
  intro hB hP hcenter hl μ hμ ν w a x hg ha hx hchamber f hf hf₀ F μ₀ ω' χ
  let z := fun i => kpFiniteHeightParameter v (ν i)
  let Pν := KPPrincipalSeriesCharacter.unramifiedTwist
    (kpFiniteUniformizer_isUniformizingElement v) Cᵥ Bᵥ P z
  let ψ := kpRootPowerCharacter Cᵥ Hᵥ c n hpowᵥ hdiagᵥ Pν.centralCharacter
  obtain ⟨hcan, hcentral, hunr⟩ := kpFinitePlaceSphericalTwist hζ c hc ρ hcoeff hJ s hs v hv P ω
    hB hP hcenter ν
  change Pν.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω'
    at hcentral
  have hψ (i j : Fin (m + 1)) (hij : i ≠ j) :
      ψ i j (kpFiniteUniformizer v) =
        ω' (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion qᵥ (kpFiniteUniformizer v))) := by
    simpa only [ψ, hcentral] using kpFinitePlaceAdelicCenterCharacter_rootPower
      hζ c hc ρ hcoeff hJ s hs v ω' i j hij (kpFiniteUniformizer v)
  have hroot : ∀ p ∈ permutationInversions (m + 1) w, ‖(ψ p.1 p.2 (kpFiniteUniformizer v) : ℂ)‖ < 1 := by
    intro p hp
    have hpne : p.1 ≠ p.2 := ((mem_permutationInversions_iff _ _ _).mp hp).1.ne
    rw [hψ _ _ hpne, norm_kpAdelicPowerCoroot hζ c hc ρ hJ s hs ω' (hl.twist D₀ c ν) hpne]
    exact Real.rpow_lt_one (IdeleAbsoluteValue.full_pos K _).le
      (kpFinitePlace_uniformizer_idele_norm_lt_one v) (mul_pos (by exact_mod_cast NeZero.pos n)
        (sub_pos.mpr (hchamber p hp)))
  have hunit (b d : Fᵥˣ) (hb : b ∈ FML.unitGroup Fᵥ) (hd : d ∈ FML.unitGroup Fᵥ) : Hᵥ b d = 1 :=
    (kpFinitePlace_pairing_on_units_iff hζ v hv b 0 (FML.ord_unitGroup Fᵥ b hb)).mpr (dvd_zero _) d hd
  have htest (b : Fᵥˣ) (j : ℤ) (hb : FML.ord Fᵥ (b : Fᵥ) = j) (hj : ¬ (n : ℤ) ∣ j) :
      ∃ d ∈ FML.unitGroup Fᵥ, Hᵥ d b ≠ 1 := by
    by_contra! h
    apply hj
    refine (kpFinitePlace_pairing_on_units_iff hζ v hv b j hb).mp fun d hd => ?_
    rw [kpFinitePlaceHilbertPairing_swap hζ v d b, h d hd, inv_one]
  have hlevel {y : ((D₀).localCocycle qᵥ).Extension} (hy : y ∈ (D₀).liftedLevel qᵥ) :
      eᵥ y ∈ (Bᵥ).lift.range :=
    (kpFinitePlaceCoverEquiv_mem_lift_range_iff hζ c hc ρ hJ s hs v hv y).mpr hy
  obtain ⟨hint, hval⟩ := kpFinitePlaceSphericalIntegral D₀ hA v Cᵥ hnᵥ Bᵥ P eᵥ Hᵥ c hpowᵥ hdiagᵥ
    (kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs) hB hunit htest μ hμ.1 ν w a x hg
    (inv_mem (hlevel ha)) (hlevel hx) hcan hunr hroot f hf hf₀
  refine ⟨hint, hval.trans ?_⟩
  have hmass : (μ (FML.ringOfIntegers Fᵥ : Set Fᵥ)).toReal = 1 := by
    rw [kpFinitePlace_integerSet_eq v]
    exact congrArg ENNReal.toReal hμ.2
  rw [hmass, kpSphericalIntertwiningScalar]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpne : p.1 ≠ p.2 := ((mem_permutationInversions_iff _ _ _).mp hp).1.ne
  have hmatch : ψ p.1 p.2 = χ p.1 p.2 := by
    simpa only [ψ, hcentral, χ] using
      kpFinitePlaceAdelicCenterCharacter_rootPower_eq hζ c hc ρ hcoeff hJ s hs v ω' hpne
  change ((1 : ℝ) : ℂ) * kpFiniteSphericalRootFactor v (ψ p.1 p.2) =
    kpFiniteSphericalRootFactor v (χ p.1 p.2)
  rw [Complex.ofReal_one, one_mul, hmatch]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
