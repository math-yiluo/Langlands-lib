import Langlands.Covering.KazhdanPatterson.KPTraceStarProduct
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData

/-! # Finite coordinates of the corrected adelic power -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GlobalClassFieldTheory.Reciprocity NumberField IsDedekindDomain BaseChange GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "A" => rootsOfUnity n K
local notation "X" => GeneralLinear r K
local notation "D" => C.datum
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "e" => kpFinitePlaceCoefficientEquiv hζ v
local notation "j" => (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
  (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm
local notation "xv" => baseChange K F r

/-- The extra sign coefficient at a finite place, expressed in the global roots of unity. -/
def kpTraceFiniteSign (n : ℕ) (x : X) : rootsOfUnity n K := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact if he : Even n then kpSignRootOfUnity he (kpStarSign (xv x)) else 1

private theorem map_sign (he : Even n) (s : ℤˣ) :
    e (kpSignRootOfUnity he s) = kpSignRootOfUnity he s := by
  apply Subtype.ext
  apply Units.ext
  change algebraMap K F ((s : ℤ) : K) = ((s : ℤ) : F)
  exact map_intCast _ _

private theorem map_correction (x : X) :
    e (kpTraceDeterminantCorrection hζ c x (.inl v)) = kpDeterminantStarCorrection H c (xv x) := by
  unfold kpTraceDeterminantCorrection kpDeterminantStarCorrection
  dsimp only
  rw [map_zpow, WeilHilbertSymbol.kpNumberFieldPlacePairing_finite]
  rfl

private theorem map_inl (a : A) :
    j (inl ((D).localCocycle (.inl v)) a) = inl σ (e a) := by
  apply (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).injective
  rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_inl]
  apply NormalizedTwoCocycle.Extension.ext
  · exact (mul_one (e a)).symm
  · rfl

private theorem map_power (x : X) :
    j (kpTraceLocalPower D x (.inl v)) = kpNthPowerLift σ n (xv x) := by
  let y := sectionMap ((D).localCocycle (.inl v)) (xv x)
  have he : projection σ (j y) = xv x := by
    change (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ (j y)).right = _
    rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
    rfl
  change j (y ^ n) = _
  rw [map_pow, pow_eq_kpNthPowerLift σ (kpFinitePlace_rootsOfUnity_pow v), he]

set_option maxHeartbeats 800000 in
theorem kpTraceFiniteStar (x : X) :
    j (inl ((D).localCocycle (.inl v)) (kpTraceDeterminantCorrection hζ c x (.inl v)) *
      (inl ((D).localCocycle (.inl v)) (kpTraceFiniteSign v n x) * kpTraceLocalPower D x (.inl v))) =
    kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c (xv x) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [map_mul, map_mul, map_inl, map_inl, map_power, map_correction, kpTwistedStarMap]
  by_cases hn : Even n
  · rw [kpTraceFiniteSign, dite_eq_left hn, map_sign, kpStarMap, dite_eq_left hn]
  · rw [kpTraceFiniteSign, dite_eq_right hn, map_one, map_one, one_mul, kpStarMap, dite_eq_right hn]

/-- The rational power lift has a restricted representative with prescribed
corrections at all places and the matching star coordinates at finite places. -/
def kpTraceStarFamily (x : X) (u : KTheory.NumberFieldPlace K → A) : Prop :=
    ∃ z : (D).RestrictedLocalCovers, (D).coverMap z = C.rationalLift (x ^ n) ∧
      (∀ w, z w = inl ((D).localCocycle w) (kpTraceDeterminantCorrection hζ c x w) *
        (inl ((D).localCocycle w) (u w) * kpTraceLocalPower D x w)) ∧
      ∀ w : HeightOneSpectrum (𝓞 K),
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w c C.hc C.ρ C.hJ C.s C.hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ w c C.hc C.ρ).symm) (z (.inl w)) =
          kpTwistedStarMap (kpFinitePlace_natCast_ne_zero w)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w 0 C.hc C.ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w) c
            (baseChange K (HeightOneSpectrum.adicAbv K w).Completion r x)

set_option maxHeartbeats 800000 in
/-- A reciprocal family extending the finite signs gives local twisted star
images at every finite place above the rational lift of the power. -/
theorem kpTrace_exists_star_family (x : X) (u : KTheory.NumberFieldPlace K → A)
    (hu : Function.HasFiniteMulSupport u) (hp : (∏ᶠ w, u w) = 1)
    (hf : ∀ w, u (.inl w) = kpTraceFiniteSign w n x) :
    kpTraceStarFamily C x u := by
  obtain ⟨z,hz,he⟩ := kpTraceLocalPower_product hζ c D C.rationalLift
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) x u hu hp
  refine ⟨z,hz,he, fun w => ?_⟩
  rw [he, hf]
  exact kpTraceFiniteStar C w x

theorem kpTraceStarFamily_of_odd (x : X) (hn : Odd n) :
    kpTraceStarFamily C x 1 := by
  refine kpTrace_exists_star_family C x 1 (by simp [Function.HasFiniteMulSupport]) (by simp) ?_
  intro w
  rw [kpTraceFiniteSign, dite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  rfl

end Langlands.KazhdanPatterson
