import Langlands.Covering.KazhdanPatterson.KPFinitePlaceTamePrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPTameFiniteSphericalIntegral
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Finite Hecke factors of the adelic spherical intertwining integral -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.GeneralLinear KTheory
open Langlands.Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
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
local notation "V" => (KTheory.NumberFieldPlace K)

open Langlands.Global _root_.MeasureTheory
open Langlands.Global.HeckeEulerProduct (norm_finiteComponent_uniformizer_of_norm_onIdeles)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (inl)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "η" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

set_option hygiene false in
local notation "hAv" => kpFinitePlace_rootsOfUnity_pow (n := n) v

set_option hygiene false in
local notation "hdiag" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "roots₊" => (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2))

private theorem longestInversions_eq :
    permutationInversions (m + 1) Fin.revPerm = roots₊ := by
  ext p
  simp [mem_permutationInversions_iff, Fin.rev_lt_rev]

/-- The product of finite Hecke quotients for the positive roots at one place, after the
norm twists determined by the inducing parameter. -/
noncomputable def kpFinitePlaceLongSphericalFactor (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
    (ν : Fin (m + 1) → ℂ) : ℂ :=
  ∏ p ∈ roots₊, kpFiniteSphericalRootFactor v
    (kpFiniteHeckeComponent v (χ p.1 p.2 * HeckeCharacter.normPower K (n * (ν p.1 - ν p.2))))

set_option maxHeartbeats 650000 in
include hcoeff in
/-- The local power-root character of an adelic twist is the corresponding finite Hecke
component, expressed in the Hilbert completion. -/
theorem kpFinitePlaceAdelicPowerRootCharacter_twist_eq_finiteHeckeComponent
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (ν : Fin (m + 1) → ℂ)
    {i j : Fin (m + 1)} (hij : i ≠ j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ) :
    kpFinitePlaceAdelicPowerRootCharacter hζ c hc ρ hJ s hs hcoeff v
        (kpEisensteinTwist D₀ c ν ω) hij =
      kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K (n * (ν i - ν j))) := by
  apply MonoidHom.ext
  intro a
  let x := kpPlaceIdeleInclusion (.inl v) a
  have he : kpAdelicPowerCoroot D₀ c hij x = kpRootPowerElement D₀ c hA i j x := by
    apply Subtype.ext
    exact (kpAdelicPowerCoroot_placeIdeleInclusion_finite hζ c hc ρ hJ s hs hcoeff v hij a).trans
      (kpFinitePlaceAdelicEmbedding_kpRootDiagonal_pow hζ c hc ρ hJ s hs v hdiag hA hij a)
  change kpEisensteinTwist D₀ c ν ω (kpAdelicPowerCoroot D₀ c hij x) = _
  rw [kpEisensteinTwist_powerCoroot, he, ← hχ.onIdeles_eq D₀ c hA]
  have hx : x =
      finiteIdeleInclusion K v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) :=
    kpPlaceIdeleInclusion_inl v a
  change (χ * HeckeCharacter.normPower K (n * (ν i - ν j))).onIdeles x = _
  exact congrArg (χ * HeckeCharacter.normPower K (n * (ν i - ν j))).onIdeles hx

private theorem norm_finiteHeckeComponent_twist_uniformizer_lt_one
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) (ν : Fin (m + 1) → ℂ)
    {i j : Fin (m + 1)} (hij : i ≠ j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ)
    (hν : l j + (ν j).re < l i + (ν i).re) :
    ‖(kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K (n * (ν i - ν j)))
      (kpFiniteUniformizer v) : ℂ)‖ < 1 := by
  let s := (n : ℂ) * (ν i - ν j)
  let ψ := χ * HeckeCharacter.normPower K s
  let k := (n : ℝ) * (l i - l j) + s.re
  have hnorm (x : Ideles K) : ‖(ψ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ k := by
    have hpos := IdeleAbsoluteValue.full_pos K x
    change ‖(χ.onIdeles x : ℂ) * ((HeckeCharacter.normPower K s).onIdeles x : ℂ)‖ = _
    rw [norm_mul, hχ.norm_onIdeles hl hij x, HeckeCharacter.normPower_onIdeles,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_add hpos]
  have hk : 0 < k := by
    dsimp only [k, s]
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.sub_re]
    convert mul_pos (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n) (sub_pos.mpr hν) using 1
    ring
  change ‖(ψ.finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
    (kpFiniteUniformizer v)) : ℂ)‖ < 1
  rw [kpFiniteUniformizer_map, norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (neg_neg_of_pos hk)

variable (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hr : 2 ≤ m + 1)
  (H : ∀ w : V, Subgroup ((D₀).localCocycle w).Extension)
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  (hLH : (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v))
  (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)
  (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  (hgen : ∀ (a : rootsOfUnity n K) (z : kpAdelicLocalProduct D₀ H),
    z.val = inl (D₀).cocycle a → ω' z = ε a)
  (htriv : ∀ x : H (.inl v), x.val ∈ (D₀).liftedLevel (.inl v) →
    ω' (kpLocalSubgroupEmbedding D₀ H (.inl v) x) = 1)

set_option hygiene false in
local notation "hB" => (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀))

set_option maxHeartbeats 1800000 in
include hcoeff hr hH hLH hgen htriv hv hε in
/-- The adelic normalized spherical factor at a tame place gives the product of the local
Hecke quotients in the chamber of positive real root gaps. -/
theorem kpLocalLongIntertwiningAtOne_eq_kpFinitePlaceLongSphericalFactor
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) (ν : Fin (m + 1) → ℂ)
    (hν : StrictAnti fun i => l i + (ν i).re)
    (hω : ∀ (a : kpPowerCenterPreimage D₀ c) (b : kpAdelicLocalProduct D₀ H),
      b.val = a.val → ω' b = kpEisensteinTwist D₀ c ν ω a)
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (μv : @Measure Fv (borel Fv)) (hμv : IsKPPlaceHaar (.inl v) μv) :
    kpLocalLongIntertwiningAtOne D₀ hA (.inl v) μv (kpLocalSphericalVector D₀ hA (.inl v)
      (H (.inl v)) (kpLocalSphericalCharacter D₀ H hB ω' (.inl v))) =
      kpFinitePlaceLongSphericalFactor (n := n) v χ ν := by
  let Dv := kpFinitePlaceNormalizedIntegralSplitData hζ v c hc ρ hJ s hs hv hr hcoeff
  obtain ⟨hDv, hLift⟩ := kpFinitePlaceNormalizedIntegralSplitData_spec hζ v c hc ρ hJ s hs hv hr hcoeff
  let P := kpFinitePlaceTamePrincipalSeries hζ c hc ρ hJ s hs hcoeff v hv Dv hDv hLift
    H hH hLH ω' ε hε hgen htriv
  have hP := kpFinitePlaceTamePrincipalSeries_isCanonicalTame hζ c hc ρ hJ s hs hcoeff v hv Dv hDv
    hLift H hH hLH ω' ε hε hgen htriv
  have hmap := kpFinitePlaceTamePrincipalSeries_transport_mem hζ c hc ρ hJ s hs hcoeff v hv Dv hDv
    hLift H hH hLH ω' ε hε hgen htriv
  have hchar := kpFinitePlaceTamePrincipalSeries_character hζ c hc ρ hJ s hs hcoeff v hv Dv hDv
    hLift H hH hLH ω' ε hε hgen htriv
  have hχ₀ := kpLocalSphericalCharacter_eq_one D₀ H hB ω' hT (.inl v) hv (by
    intro x hx b hb
    have he : b = kpLocalSubgroupEmbedding D₀ H (.inl v) ⟨x, hx.2⟩ := Subtype.ext hb
    rw [he]
    exact htriv _ hx.1)
  rw [← kpFinitePlaceSphericalScalar_eq_kpLocalSphericalVector hζ c hc ρ hJ s hs hcoeff v hv Dv hDv
    hLift P hP H (hH.1 _) hB ω' hmap hchar hχ₀]
  have hcentral (z : Subgroup.center (leviPreimage (singletons (m + 1)) σv))
      (hz : jv z.val.val ∈ kpPowerCenterPreimage D₀ c) :
      P.centralCharacter z = kpEisensteinTwist D₀ c ν ω ⟨_, hz⟩ := by
    let a : P.subgroup := ⟨z.val, P.maximal.center_le z.property⟩
    change P.character a = _
    rw [hchar a]
    exact hω _ _ rfl
  have hroot_eq (i j : Fin (m + 1)) (hij : i < j) :
      kpRootPowerCharacter σv η c n hAv hdiag P.centralCharacter i j =
        kpFiniteHeckeComponent v (χ i j * HeckeCharacter.normPower K (n * (ν i - ν j))) :=
    (kpFinitePlace_rootPowerCharacter_eq_adelic hζ c hc ρ hJ s hs hcoeff v P.centralCharacter
      (kpEisensteinTwist D₀ c ν ω) hcentral hij.ne).trans
      (kpFinitePlaceAdelicPowerRootCharacter_twist_eq_finiteHeckeComponent hζ c hc ρ hJ s hs hcoeff v
        ω ν hij.ne (hχ i j hij))
  have hroot (p : Fin (m + 1) × Fin (m + 1)) (hp : p ∈ permutationInversions (m + 1) Fin.revPerm) :
      ‖(kpRootPowerCharacter σv η c n hAv hdiag P.centralCharacter p.1 p.2
        (kpFiniteUniformizer v) : ℂ)‖ < 1 := by
    have hij := ((mem_permutationInversions_iff (m + 1) Fin.revPerm p).mp hp).1
    rw [hroot_eq p.1 p.2 hij]
    exact norm_finiteHeckeComponent_twist_uniformizer_lt_one hζ c hc ρ hJ s hs v hl ν
      hij.ne (hχ _ _ hij) (hν hij)
  unfold kpFinitePlaceSphericalScalar
  rw [kpLocalLongIntertwiningAtOne_eq_prod_finiteSphericalRootFactor hζ c hc ρ hJ s hs hcoeff v hv
    Dv hDv hLift P hP μv hμv hroot, longestInversions_eq, kpFinitePlaceLongSphericalFactor]
  exact Finset.prod_congr rfl fun p hp => congrArg (kpFiniteSphericalRootFactor v)
    (hroot_eq p.1 p.2 (Finset.mem_filter.mp hp).2)

end Langlands.KazhdanPatterson
