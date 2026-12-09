import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPPlaceSetIntertwiningSpherical
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof

/-! # The finite-place long integral in local spherical coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory NumberField IsDedekindDomain Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open GeneralLinear.Iwasawa (diagonalUnits)
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

private def inversionRootEquiv {r : ℕ} (w : Equiv.Perm (Fin r)) :
    InversionRoot w ≃ permutationInversions r w⁻¹ :=
  Equiv.subtypeEquivRight fun p => (mem_permutationInversions_iff r w⁻¹ p).symm

private theorem inversionCoordinates_symm_eq_weylInversionUnipotent {F : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ} (w : Equiv.Perm (Fin r))
    (X : InversionRoot w → F) :
    ((inversionCoordinates w).symm X).val =
      (weylInversionUnipotent w (X ∘ (inversionRootEquiv w).symm)).val := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry, weylInversionUnipotent_val, Matrix.add_apply,
    weylInversionMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : IsInversionRoot w (i, j)
  · have hm := (mem_permutationInversions_iff r w⁻¹ (i, j)).mpr h
    rw [dite_eq_left h, dite_eq_left hm, ite_eq_right h.1.ne, zero_add]
    rfl
  · have hm : ¬ (i, j) ∈ permutationInversions r w⁻¹ :=
      fun hmem => h ((mem_permutationInversions_iff r w⁻¹ (i, j)).mp hmem)
    simp [h, hm]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val) (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "e" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))

/-- The lift of the longest permutation obtained by transporting the adelic local coordinate
section to the finite-place Kazhdan–Patterson cover. -/
def kpFinitePlaceLongWeylLift : (σv).Extension :=
  e (sectionMap ((D₀).localCocycle (.inl v)) (GroupScheme.GeneralLinear.permGL Fv w₀))

set_option hygiene false in
local notation "gv" => kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v

theorem projection_kpFinitePlaceLongWeylLift :
    projection σv gv = permutation (m + 1) Fv w₀ := by
  change (gv).right = _
  unfold kpFinitePlaceLongWeylLift
  rw [WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
  exact (projection_sectionMap ((D₀).localCocycle (.inl v)) _).trans (permGL_eq_permutation w₀)

set_option maxHeartbeats 600000 in
private theorem kpFinitePlaceCoverEquiv_symm_kpInversionLift
    (Dv : LocalSplitData (projection σv)) (w : Equiv.Perm (Fin (m + 1)))
    (X : InversionRoot w → Fv) :
    (e).symm (kpInversionLift σv hnv w X) = kpLocalUpperUnipotentLift D₀ hA (.inl v)
      (weylInversionUnipotent w (X ∘ (inversionRootEquiv w).symm)) := by
  have hu := kpUpperUnipotentLift_mem σv Dv hnv
    (⟨((inversionCoordinates w).symm X).val,
      inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).2⟩ :
      upperUnipotent (m + 1) Fv)
  change kpInversionLift σv hnv w X ∈ kpWhittakerSubgroup σv Dv hnv at hu
  obtain ⟨a, ha⟩ := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent
    hζ c hc ρ hJ s hs v Dv hu
  refine ha.symm.trans (congrArg (kpLocalUpperUnipotentLift D₀ hA (.inl v)) (Subtype.ext ?_))
  rw [← projection_kpLocalUpperUnipotentLift D₀ hA (.inl v) a, ha]
  change ((e).symm (kpInversionLift σv hnv w X)).right = _
  rw [kpFinitePlaceCoverEquiv_symm_right]
  exact (projection_kpInversionLift X).trans (inversionCoordinates_symm_eq_weylInversionUnipotent w X)

set_option maxHeartbeats 600000 in
/-- The long integral in the adelic local coordinates is the local standard integral after
transport through the finite-place cover equivalence. The measure on the lifted subgroup
is the product-coordinate measure associated to the same additive Haar measure. -/
theorem kpLocalLongIntertwiningAtOne_eq_integral_kpInversionMeasure
    (Dv : LocalSplitData (projection σv)) (μv : @Measure Fv (borel Fv))
    (hμv : letI : MeasurableSpace Fv := borel Fv; μv.IsAddHaarMeasure)
    (φ : ((D₀).localCocycle (.inl v)).Extension → ℂ) :
    kpLocalLongIntertwiningAtOne D₀ hA (.inl v) μv φ =
      ∫ a, φ ((e).symm (gv⁻¹ * a.val)) ∂(kpInversionMeasure Dv hnv
        (projection_kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v) μv) := by
  classical
  let : MeasurableSpace Fv := borel Fv
  let : BorelSpace Fv := ⟨rfl⟩
  let : μv.IsAddHaarMeasure := hμv
  let : SecondCountableTopology Fv := HarmonicAnalysis.GeneralLocalField.secondCountableTopology Fv
  let q := MeasurableEquiv.piCongrLeft (fun _ : permutationInversions (m + 1) w₀⁻¹ => Fv)
    (inversionRootEquiv w₀)
  have hq := measurePreserving_piCongrLeft (fun _ : permutationInversions (m + 1) w₀⁻¹ => μv)
    (inversionRootEquiv w₀)
  let ψ (Y : permutationInversions (m + 1) w₀⁻¹ → Fv) :=
    φ ((sectionMap ((D₀).localCocycle (.inl v)) (GroupScheme.GeneralLinear.permGL Fv w₀))⁻¹ *
      kpLocalUpperUnipotentLift D₀ hA (.inl v) (weylInversionUnipotent w₀ Y))
  rw [integral_kpInversionMeasure]
  calc
    _ = ∫ Y, ψ Y ∂(Measure.pi fun _ => μv) := by
      simp only [kpLocalLongIntertwiningAtOne, kpLocalLongIntertwiningIntegral, mul_one]
      rfl
    _ = ∫ X, ψ (q X) ∂(Measure.pi fun _ => μv) :=
      (hq.integral_comp q.measurableEmbedding ψ).symm
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      change ψ (q X) = φ ((e).symm (gv⁻¹ * kpInversionLift σv hnv w₀ X))
      rw [kpFinitePlaceLongWeylLift, map_mul (e).symm, map_inv (e).symm, MulEquiv.symm_apply_apply,
        kpFinitePlaceCoverEquiv_symm_kpInversionLift hζ c hc ρ hJ s hs v Dv]
      rfl

set_option maxHeartbeats 600000 in
/-- On a normalized canonical tame spherical vector, the finite-place long integral in adelic
coordinates is the product of the local rank-one factors. The Weyl lift used by the integral
must land in the lifted integral subgroup of the local splitting data. -/
theorem kpLocalLongIntertwiningAtOne_eq_prod_rankOneFactor
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)
    (hgK : gv ∈ Dv.lift.range)
    (H : Fvˣ →* Fvˣ →* rootsOfUnity n Fv) (hAv : ∀ a : rootsOfUnity n Fv, a ^ n = 1)
    (hσv : ∀ a b : Fin (m + 1) → Fvˣ,
      σv (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (hunit : ∀ a b : Fvˣ, a ∈ FML.unitGroup Fv → b ∈ FML.unitGroup Fv → H a b = 1)
    (htest : ∀ (a : Fvˣ) (z : ℤ), FML.ord Fv (a : Fv) = z → ¬ (n : ℤ) ∣ z →
      ∃ b ∈ FML.unitGroup Fv, H b a ≠ 1)
    {π : Fvˣ} (hπ : FML.ord Fv (π : Fv) = 1)
    (μv : @Measure Fv (borel Fv))
    (hμv : letI : MeasurableSpace Fv := borel Fv; μv.IsAddHaarMeasure)
    (hroot : ∀ ij ∈ permutationInversions (m + 1) w₀,
      ‖(kpRootPowerCharacter σv H c n hAv hσv P.centralCharacter ij.1 ij.2 π : ℂ)‖ < 1)
    (f : (letI := Dv.topology; (P.principalSeries hnv).obj))
    (hf : letI := Dv.topology; f ∈ fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range)
    (hf1 : P.scalarValue hnv f 1 = 1) :
    kpLocalLongIntertwiningAtOne D₀ hA (.inl v) μv (fun x => P.scalarValue hnv f (e x)) =
      ∏ ij ∈ permutationInversions (m + 1) w₀,
        kpSphericalRankOneFactor (μv (FML.ringOfIntegers Fv : Set Fv)).toReal π
          (kpRootPowerCharacter σv H c n hAv hσv P.centralCharacter ij.1 ij.2) := by
  let g : (σv).Extension := gv
  have hg : projection σv g = permutation (m + 1) Fv w₀ :=
    projection_kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v
  have hcondition : P.PowerRootCondition hnv π w₀ :=
    P.powerRootCondition_of_norm hnv H c hAv hσv fun i j hij hw =>
      hroot (i, j) ((mem_permutationInversions_iff (m + 1) w₀ (i, j)).mpr ⟨hij, hw⟩)
  obtain ⟨I, hI⟩ := exists_hasKPIntertwiningIntegral_coordinate
    hnv μv hμv hπ _ w₀ rfl P g hg hcondition
  have hval := scalarValue_one_of_hasKPIntertwiningIntegral_spherical hnv hDv H hAv hσv
    hunit htest hπ μv hμv _ w₀ rfl P hP g hg hgK hroot I hI f hf
  have heval := (hI f 1).2
  simp only [mul_one] at heval
  rw [kpLocalLongIntertwiningAtOne_eq_integral_kpInversionMeasure hζ c hc ρ hJ s hs v
    Dv μv hμv]
  simp only [MulEquiv.apply_symm_apply]
  exact heval.symm.trans (hval.trans (by rw [hf1, mul_one]))

end Langlands.KazhdanPatterson
