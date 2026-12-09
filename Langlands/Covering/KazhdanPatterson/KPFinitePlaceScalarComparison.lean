import Langlands.Covering.KazhdanPatterson.KPFinitePlaceInducingData
import Langlands.Covering.KazhdanPatterson.KPIwahoriWeylCoordinates
import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement
import Langlands.Covering.GenuineBorelIntertwiningComposition

/-! # The finite-place scalar comparison -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open IsDedekindDomain KTheory NumberField ValuativeRel MeasureTheory
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GroupTheory
open GeneralLinear (permutation permutationInversions InversionRoot IsInversionRoot)
open GeneralLinear.BlockShape (singletons)
open BushnellKutzko.SplitTypeJacquet (J0 blkOf)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (p : HeightOneSpectrum (𝓞 K)) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "v" => (Sum.inl p : NumberFieldPlace K)
set_option hygiene false in
local notation "F" => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "D₀" => @kpNumberFieldAdelicCocycleData K _ _ n _ hζ (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "E₀" => NormalizedTwoCocycle.Extension ((D₀).localCocycle v)
set_option hygiene false in
local notation "σ" => @kpFinitePlaceLocalCocycle K _ _ n _ hζ p (m + 1) c hc ρ
set_option hygiene false in
local notation "Φ" => @kpFinitePlaceCoverEquiv K _ _ n _ hζ p (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "degreeNZ" => kpFinitePlace_natCast_ne_zero (n := n) p
set_option hygiene false in
local notation "hA₀" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)

set_option hygiene false in
local notation "Dv" => @kpFinitePlaceIntegralSplitData K _ _ n _ (m + 1) hζ p c hc ρ J hJ s hs hv
set_option hygiene false in
local notation "I" => @OpenSubgroup.toSubgroup (σ).Extension _ (Dv).topology
  (kpLiftedUpperIwahori σ Dv)
set_option hygiene false in
local notation "I₀" => kpLocalLiftedIwahori D₀ p

/-- The finite-place cover equivalence identifies the two lifted upper Iwahori subgroups. -/
theorem kpFinitePlaceCoverEquiv_symm_mem_iwahori_iff (x : (σ).Extension) :
    (Φ).symm x ∈ I₀ ↔ x ∈ I := by
  let B := J0 F (blkOf (singletons (m + 1)))
  change ((Φ).symm x ∈ (D₀).liftedLevel v ∧ ((Φ).symm x).right ∈ B) ↔
    (x ∈ (Dv).lift.range ∧ x.right ∈ B)
  rw [kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ p c hc ρ hJ s hs hv x,
    kpFinitePlaceCoverEquiv_symm_right]
  rfl

set_option hygiene false in
local notation "w₀" => (Fin.revPerm (n := m + 1))
set_option hygiene false in
local notation "g₀" => sectionMap σ (permutation (m + 1) F w₀)
set_option hygiene false in
local notation "g₀'" => sectionMap ((D₀).localCocycle v)
  (GroupScheme.GeneralLinear.permGL F w₀)

include hv in
private theorem kpFinitePlaceCoverEquiv_symm_longestSection : (Φ).symm g₀ = g₀' := by
  apply (Φ).symm_apply_eq.mpr
  rw [permGL_eq_permutation]
  symm
  apply kpFinitePlaceCoverEquiv_sectionMap_of_integral_monomial hζ p c hc ρ hJ s hs hv
  · exact permutation_mem_integralSubgroup _ _
  · rw [permutation_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding _ _

private def inversionIndexEquiv (w : Equiv.Perm (Fin (m + 1))) :
    permutationInversions (m + 1) w⁻¹ ≃ InversionRoot w :=
  Equiv.subtypeEquivRight fun ij => GeneralLinear.mem_permutationInversions_iff (m + 1) w⁻¹ ij

private theorem inversionCoordinates_symm_eq_weylInversionUnipotent
    (w : Equiv.Perm (Fin (m + 1))) (Y : permutationInversions (m + 1) w⁻¹ → F) :
    ((GeneralLinear.inversionCoordinates w).symm (Y ∘ (inversionIndexEquiv w).symm)).val =
      (weylInversionUnipotent w Y).val := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.inversionCoordinates_symm_entry, weylInversionUnipotent_val]
  simp only [Matrix.add_apply, weylInversionMatrix, Matrix.of_apply]
  by_cases h : IsInversionRoot w (i, j)
  · have hin := (GeneralLinear.mem_permutationInversions_iff (m + 1) w⁻¹ (i, j)).mpr h
    rw [dite_eq_left h, dite_eq_left hin, Matrix.one_apply_ne h.1.ne, zero_add]
    rfl
  · have hout := mt (GeneralLinear.mem_permutationInversions_iff (m + 1) w⁻¹ (i, j)).mp h
    rw [dite_eq_right h, dite_eq_right hout, add_zero, Matrix.one_apply]

include hv in
private theorem kpFinitePlaceCoverEquiv_symm_inversionLift
    (w : Equiv.Perm (Fin (m + 1))) (Y : permutationInversions (m + 1) w⁻¹ → F) :
    (Φ).symm (kpInversionLift σ degreeNZ w (Y ∘ (inversionIndexEquiv w).symm)) =
      kpLocalUpperUnipotentLift D₀ hA₀ v (weylInversionUnipotent w Y) := by
  let x := kpInversionLift σ degreeNZ w (Y ∘ (inversionIndexEquiv w).symm)
  have hx : x ∈ kpWhittakerSubgroup σ Dv degreeNZ := kpUpperUnipotentLift_mem σ Dv degreeNZ _
  obtain ⟨u, hu⟩ := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent
    hζ c hc ρ hJ s hs p Dv hx
  change kpLocalUpperUnipotentLift D₀ hA₀ v u = (Φ).symm x at hu
  have hproj : u.val = ((Φ).symm x).right :=
    (projection_kpLocalUpperUnipotentLift D₀ hA₀ v u).symm.trans
      (congrArg NormalizedTwoCocycle.Extension.right hu)
  have hlin : u.val = (weylInversionUnipotent w Y).val :=
    Eq.trans hproj (Eq.trans (kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs p x)
      ((projection_kpInversionLift (Y ∘ (inversionIndexEquiv w).symm)).trans
        (inversionCoordinates_symm_eq_weylInversionUnipotent p w Y)))
  exact hu.symm.trans (congrArg (kpLocalUpperUnipotentLift D₀ hA₀ v) (Subtype.ext hlin))

private local instance : MeasurableSpace F := borel F

/-- Scalar values of the genuine standard intertwiner agree with the long integral
written in the original local cocycle coordinates, with absolute convergence. -/
theorem kpFinitePlace_scalarValue_longIntegral
    {εv : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P : KPPrincipalSeriesCharacter σ Dv εv)
    (μ : Measure F) [SigmaFinite μ]
    {g : (σ).Extension} (hsection : g = g₀)
    (hg : projection σ g = permutation (m + 1) F w₀)
    (A : KPPrincipalSeriesIntertwiner degreeNZ P (P.weylTwist hg))
    (hA : HasKPIntertwiningIntegral degreeNZ P hg (kpInversionMeasure Dv degreeNZ hg μ) A)
    (a : letI := (Dv).topology; (P.principalSeries degreeNZ).obj) (φ : E₀ → ℂ)
    (ha : P.scalarValue degreeNZ a = φ ∘ (Φ).symm) (y : E₀) :
    Integrable (fun Y : permutationInversions (m + 1) w₀⁻¹ → F =>
      φ ((g₀')⁻¹ * kpLocalUpperUnipotentLift D₀ hA₀ v (weylInversionUnipotent w₀ Y) * y))
      (Measure.pi fun _ => μ) ∧
    (P.weylTwist hg).scalarValue degreeNZ (A a) (Φ y) =
      kpLocalLongIntertwiningIntegral D₀ hA₀ v μ φ y := by
  subst g
  let : TopologicalSpace (σ).Extension := (Dv).topology
  let T (X : InversionRoot w₀ → F) :=
    P.scalarValue degreeNZ a (g₀⁻¹ * kpInversionLift σ degreeNZ w₀ X * Φ y)
  have hT (Y : permutationInversions (m + 1) w₀⁻¹ → F) :
      T (Y ∘ (inversionIndexEquiv w₀).symm) =
        φ ((g₀')⁻¹ * kpLocalUpperUnipotentLift D₀ hA₀ v (weylInversionUnipotent w₀ Y) * y) := by
    change P.scalarValue degreeNZ a _ = _
    rw [ha, Function.comp_apply, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply,
      kpFinitePlaceCoverEquiv_symm_longestSection hζ p c hc ρ hJ s hs hv,
      kpFinitePlaceCoverEquiv_symm_inversionLift hζ p c hc ρ hJ s hs hv]
  obtain ⟨hInt, hVal⟩ := hA a (Φ y)
  rw [integrable_kpInversionMeasure_iff hg] at hInt
  rw [integral_kpInversionMeasure hg] at hVal
  refine ⟨?_, ?_⟩
  · exact ((integrable_pi_comp_equiv_iff (inversionIndexEquiv w₀) μ T).mpr hInt).congr
      (Filter.Eventually.of_forall hT)
  · exact hVal.trans ((integral_pi_comp_equiv (inversionIndexEquiv w₀) μ T).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall hT)))

section ScalarValues

variable {H : ∀ w, Subgroup ((D₀).localCocycle w).Extension}
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)

set_option hygiene false in
local notation "H₀" => kpAdelicLocalProduct (K := K) (n := n) (r := m + 1) D₀ H

variable (hB : H₀ ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)) (ω' : H₀ →* ℂˣ)
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (hC : kpPowerCenterPreimage D₀ c ≤ H₀)
  (hω' : ∀ z : kpPowerCenterPreimage D₀ c, ω' ⟨z.val, hC z.property⟩ = ω z)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n K))
  (hω : ∀ a : rootsOfUnity n K, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ =
    ε.val a)

set_option hygiene false in
local notation "χ" => kpLocalSphericalCharacter D₀ H hB ω' v

variable (hχ : ∀ a : H v, a.val ∈ (D₀).liftedLevel v → χ a = 1)

set_option hygiene false in
local notation "P" => kpFinitePlacePrincipalSeriesCharacter hζ p c hc ρ hJ s hs hH hv hB ω' hC hω' ε hω hχ
set_option hygiene false in
local notation "ι" => @kpFinitePlaceInducingSubgroupToLocal K _ _ n _ m hζ p c hc ρ J hJ s hs H

/-- A function with the original normalized inducing law and right upper-Iwahori
invariance is realized as an upper-Iwahori fixed principal-series vector. -/
theorem exists_kpFinitePlace_scalarValue_eq
    (φ : E₀ → ℂ)
    (hφ : ∀ (a : H v) (u y : E₀), u ∈ kpLocalLiftedUnipotent D₀ hA₀ v →
      φ (a.val * u * y) = (χ a : ℂ) * φ y)
    (hInv : ∀ y k : E₀, k ∈ I₀ → φ (y * k) = φ y) :
    letI := (Dv).topology
    ∃ a : ((P).principalSeries degreeNZ).obj,
      (P).scalarValue degreeNZ a = φ ∘ (Φ).symm ∧
      a ∈ fixedVectors ((P).principalSeries degreeNZ).obj.representation I := by
  let : TopologicalSpace (σ).Extension := (Dv).topology
  let S := φ ∘ (Φ).symm
  have hU (u : (σ).Extension) (hu : u ∈ kpWhittakerSubgroup σ Dv degreeNZ) (y : (σ).Extension) :
      S (u * y) = S y := by
    change φ ((Φ).symm (u * y)) = φ ((Φ).symm y)
    rw [map_mul]
    have he := hφ 1 ((Φ).symm u) ((Φ).symm y)
      (kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs p Dv hu)
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using he
  have hΩ (a : (P).subgroup) (y : (σ).Extension) :
      S (a.val.val * y) = (((kpTorusHalfModulus σ Dv degreeNZ a.val : ℝ≥0) : ℝ) : ℂ) *
        ((P).character a : ℂ) * S y := by
    change φ ((Φ).symm (a.val.val * y)) = _
    rw [map_mul]
    change φ ((ι a).val * (Φ).symm y) = _
    have he : φ ((ι a).val * (Φ).symm y) = (χ (ι a) : ℂ) * S y := by
      simpa only [S, Function.comp_apply, mul_one] using hφ (ι a) 1 ((Φ).symm y) (Subgroup.one_mem _)
    exact he.trans (congrArg (fun z : ℂ => z * S y)
      (kpFinitePlace_normalizedInducingCharacter hζ p c hc ρ hJ s hs hv hB ω' a))
  have hK (k : (σ).Extension) (hk : k ∈ I) (y : (σ).Extension) : S (y * k) = S y := by
    change φ ((Φ).symm (y * k)) = φ ((Φ).symm y)
    rw [map_mul]
    exact hInv _ _ ((kpFinitePlaceCoverEquiv_symm_mem_iwahori_iff hζ p c hc ρ hJ s hs hv k).mpr hk)
  obtain ⟨a, ha⟩ := (P).exists_scalarValue_eq degreeNZ S hU hΩ (kpLiftedUpperIwahori σ Dv)
    (fun k y => hK k.val k.property y)
  refine ⟨a, ha, ((P).mem_fixedVectors_iff_scalarValue_mul a).mpr ?_⟩
  intro k hk y
  rw [ha]
  exact hK k hk y

end ScalarValues

end Langlands.KazhdanPatterson.WeilHilbertSymbol
