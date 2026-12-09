import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalData
import Langlands.Covering.KazhdanPatterson.KPRootSphericalEulerProduct
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell

/-! # Euler factors of the tame finite-place spherical integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory NumberField IsDedekindDomain Langlands.GeneralLinear KTheory ValuativeRel
open Langlands.Covering.GenuineAutomorphic (permGL_eq_permutation)
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
    (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "e" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

set_option hygiene false in
local notation "hAv" => kpFinitePlace_rootsOfUnity_pow (n := n) v

set_option hygiene false in
local notation "hdiag" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v

set_option hygiene false in
local notation "ζv" => primitiveRoots_finitePlaceCompletion_nonempty hζ v

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))

private theorem kpFinitePlaceIntegerSet_eq :
    (FML.ringOfIntegers Fv : Set Fv) =
      (kpNumberFieldIntegralRings (K := K) (.inl v) : Set (placeCompletion K (.inl v))) := by
  ext x
  have hnorm : x ∈ FML.ringOfIntegers Fv ↔ ‖x‖ ≤ 1 := by
    change valuation Fv x ≤ 1 ↔ ‖x‖ ≤ 1
    rw [← (valuation Fv).map_one, ← Valuation.vle_iff_le (valuation Fv),
      finitePlaceCompletion_vle_iff v, norm_one]
  exact hnorm.trans (mem_kpNumberFieldIntegralRings_iff_norm v x).symm

private theorem kpFinitePlaceHilbertPairing_unit_iff
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (a : Fvˣ) (k : ℤ) (ha : FML.ord Fv (a : Fv) = k) :
    (∀ b ∈ FML.unitGroup Fv, H a b = 1) ↔ (n : ℤ) ∣ k := by
  have hres : (n : 𝓀[Fv]) ≠ 0 :=
    natCast_residue_finitePlaceCompletion_ne_zero v hv
  let H₀ : Fvˣ →* Fvˣ →* rootsOfUnity n Fv :=
    @KTheory.hilbertNormResiduePairing Fv _ (finitePlaceLocalArtinCompletionValuativeRel v)
      _ (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v) n _ ζv
  have hpair : H = H₀⁻¹ := by
    unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing H₀
    with_reducible_and_instances rfl
  exact @hilbert_forall_unitGroup_eq_one_iff Fv _
    (finitePlaceLocalArtinCompletionValuativeRel v) _
    (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v) n _ ζv H (Or.inr hpair) hres a k ha

private theorem kpFinitePlaceHilbertPairing_of_integralUnits
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (a b : Fvˣ) (ha : a ∈ FML.unitGroup Fv) (hb : b ∈ FML.unitGroup Fv) : H a b = 1 :=
  (kpFinitePlaceHilbertPairing_unit_iff hζ v hv a 0 (FML.ord_unitGroup Fv a ha)).mpr
    (dvd_zero _) b hb

private theorem exists_integralUnit_kpFinitePlaceHilbertPairing_ne_one
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (a : Fvˣ) (k : ℤ) (ha : FML.ord Fv (a : Fv) = k) (hk : ¬ (n : ℤ) ∣ k) :
    ∃ b ∈ FML.unitGroup Fv, H b a ≠ 1 := by
  by_contra! h
  apply hk
  refine (kpFinitePlaceHilbertPairing_unit_iff hζ v hv a k ha).mp fun b hb => ?_
  rw [kpFinitePlaceHilbertPairing_swap hζ v b a, h b hb, inv_one]

include hcoeff in
/-- The restriction of the adelic power-coroot character along the insertion of
one finite-place component. -/
noncomputable def kpFinitePlaceAdelicPowerRootCharacter (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    {i j : Fin (m + 1)} (hij : i ≠ j) : Fvˣ →* ℂˣ :=
  ω.comp ((WeilHilbertSymbol.kpAdelicPowerCorootHom hζ c hc ρ hJ s hs hcoeff hij).comp
    (kpPlaceIdeleInclusion (.inl v)))

set_option maxHeartbeats 600000 in
include hcoeff in
/-- The local power-root character agrees with the finite restriction of the adelic
character if the local inducing character agrees on the embedded torus center. -/
theorem kpFinitePlace_rootPowerCharacter_eq_adelic
    (ωv : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σv) →* ℂˣ)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σv))
      (hz : jv z.val.val ∈ kpPowerCenterPreimage D₀ c), ωv z = ω ⟨_, hz⟩)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    kpRootPowerCharacter σv H c n hAv hdiag ωv i j =
      kpFinitePlaceAdelicPowerRootCharacter hζ c hc ρ hJ s hs hcoeff v ω hij := by
  apply MonoidHom.ext
  intro a
  let z := kpTorusPowerSection σv H c n hAv hdiag (kpRootDiagonal i j a)
  let b := kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion (.inl v) a)
  have heq : b.val = jv z.val.val :=
    kpAdelicPowerCoroot_placeIdeleInclusion_finite hζ c hc ρ hJ s hs hcoeff v hij a
  exact (hω z (heq ▸ b.property)).trans (congrArg ω (Subtype.ext heq.symm))

set_option maxHeartbeats 600000 in
include hcoeff in
/-- The power-root characters of a canonical tame inducing datum are unramified. -/
theorem kpFinitePlace_rootPowerCharacter_eq_one_on_units
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)
    (i j : Fin (m + 1)) (a : Fvˣ) (ha : a ∈ FML.unitGroup Fv) :
    kpRootPowerCharacter σv H c n hAv hdiag P.centralCharacter i j a = 1 := by
  let z := kpTorusPowerSection σv H c n hAv hdiag (kpRootDiagonal i j a)
  change P.character (Subgroup.inclusion P.maximal.center_le z) = 1
  refine hP.2 _ ?_
  change sectionMap σv (diagonalUnits (kpRootDiagonal i j a ^ n)) ∈ Dv.lift.range
  exact sectionMap_diagonalUnits_mem_range σv Dv hnv hDv
    (fun k => pow_mem (kpRootDiagonal_mem_unitGroup i j ha k) n)

set_option maxHeartbeats 850000 in
include hcoeff in
/-- For the tame spherical vector at a finite place with integral volume one, the long integral
is the product of the root Tate quotients in its chamber of absolute convergence. -/
theorem kpLocalLongIntertwiningAtOne_eq_prod_finiteSphericalRootFactor
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    (hLift : ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)
    (μv : @Measure Fv (borel Fv)) (hμv : IsKPPlaceHaar (.inl v) μv)
    (hroot : ∀ p ∈ permutationInversions (m + 1) w₀,
      ‖(kpRootPowerCharacter σv H c n hAv hdiag P.centralCharacter p.1 p.2
        (kpFiniteUniformizer v) : ℂ)‖ < 1) :
    letI := Dv.topology
    let f : fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range :=
      kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP
    kpLocalLongIntertwiningAtOne D₀ hA (.inl v) μv (fun x => P.scalarValue hnv f.val (e x)) =
      ∏ p ∈ permutationInversions (m + 1) w₀,
        kpFiniteSphericalRootFactor v (kpRootPowerCharacter σv H c n hAv hdiag
          P.centralCharacter p.1 p.2) := by
  let := Dv.topology
  let f : fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range :=
    kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP
  let χ := kpRootPowerCharacter σv H c n hAv hdiag P.centralCharacter
  let π := kpFiniteUniformizer v
  have hm : (μv (FML.ringOfIntegers Fv : Set Fv)).toReal = 1 := by
    have he := kpFinitePlaceIntegerSet_eq v
    rw [he]
    exact congrArg ENNReal.toReal hμv.2
  have hvalue : P.scalarValue hnv f.val 1 = 1 :=
    kpFinitePlaceNormalizedSphericalVector_scalarValue_one hζ c hc ρ hcoeff v Dv hDv P hP
  change kpLocalLongIntertwiningAtOne D₀ hA (.inl v) μv
    (fun x => P.scalarValue hnv f.val (e x)) = _
  calc
    _ = ∏ p ∈ permutationInversions (m + 1) w₀,
          kpSphericalRankOneFactor (μv (FML.ringOfIntegers Fv : Set Fv)).toReal π (χ p.1 p.2) :=
      kpLocalLongIntertwiningAtOne_eq_prod_rankOneFactor hζ c hc ρ hJ s hs v Dv hDv P hP
        (kpFinitePlaceLongWeylLift_mem_normalizedIntegralLevel hζ c hc ρ hJ s hs v Dv hDv hLift)
        H hAv hdiag (kpFinitePlaceHilbertPairing_of_integralUnits hζ v hv)
        (exists_integralUnit_kpFinitePlaceHilbertPairing_ne_one hζ v hv) (kpFiniteUniformizer_ord v)
        μv hμv.1 hroot f.val f.property hvalue
    _ = kpSphericalIntertwiningScalar π 1 w₀ χ := by
      rw [hm]
      exact (kpSphericalIntertwiningScalar_eq_prod (kpFiniteUniformizer_ord v) 1 w₀ χ
        (kpFinitePlace_rootPowerCharacter_eq_one_on_units hζ c hc ρ hcoeff v Dv hDv P hP)).symm
    _ = _ := by
      unfold kpSphericalIntertwiningScalar kpFiniteSphericalRootFactor
      simp only [Complex.ofReal_one, one_mul, χ, π]

end Langlands.KazhdanPatterson
