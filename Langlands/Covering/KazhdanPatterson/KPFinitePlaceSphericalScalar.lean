import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalData
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-! # Tame spherical vectors in the two finite-place presentations -/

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
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "V" => (NumberFieldPlace K)

set_option maxHeartbeats 600000 in
/-- The Borel half modulus restricts along the finite-place insertion to the principal-series
half modulus of the local covered torus. -/
theorem borelHalfModulus_kpFinitePlaceAdelicEmbedding_eq_kpTorusHalfModulus
    (Dv : LocalSplitData (projection σv))
    (a : leviPreimage (BlockShape.singletons (m + 1)) σv)
    (ha : jv a.val ∈ borelPreimage (kpNumberFieldAdelicProjection D₀)) :
    (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨_, ha⟩ : ℂ) =
      (((kpTorusHalfModulus σv Dv hnv a : ℝ≥0) : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := exists_projection_eq_diagonalUnits a
  have ht' : ((projection σv a.val : GeneralLinear (m + 1) Fv) : Matrix (Fin (m + 1)) (Fin (m + 1)) Fv) =
      Matrix.diagonal fun i => (t i : Fv) := by
    rw [ht, GeneralLinear.Iwasawa.diagonalUnits_val]
  rw [borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs v a.val t ht',
    kpTorusHalfModulus_val, kpTorusModulus_eq hnv a t ht', Real.coe_sqrt,
    coe_upperRootProduct_one,
    sqrt_prod_Ioi_div_eq_prod_rpow_borelRho _ (fun i => NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (Units.ne_zero _)))]

include hcoeff in
/-- The normalized fixed vector evaluated after transporting the adelic local coordinate. -/
noncomputable def kpFinitePlaceSphericalScalar
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)
    (x : ((D₀).localCocycle (.inl v)).Extension) : ℂ :=
  P.scalarValue hnv (kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP).val (e x)

set_option maxHeartbeats 1100000 in
include hcoeff in
/-- The two normalized vectors agree when the local inducing datum is transported from the
adelic character and the latter is trivial on the local integral diagonal level. -/
theorem kpFinitePlaceSphericalScalar_eq_kpLocalSphericalVector
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    (hLift : ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)
    (H : ∀ w : V, Subgroup ((D₀).localCocycle w).Extension)
    (hH : H (.inl v) ≤ kpLocalTorusPreimage D₀ (.inl v))
    (hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
    (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
    (hPmap : ∀ a : P.subgroup, (e).symm a.val.val ∈ H (.inl v))
    (hPchar : ∀ a : P.subgroup, P.character a =
      ω' (kpLocalSubgroupEmbedding D₀ H (.inl v) ⟨_, hPmap a⟩))
    (hχ : ∀ a : H (.inl v), a.val ∈ (D₀).liftedLevel (.inl v) →
      kpLocalSphericalCharacter D₀ H hB ω' (.inl v) a = 1) :
    kpFinitePlaceSphericalScalar hζ c hc ρ hJ s hs hcoeff v Dv hDv P hP =
      kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v))
        (kpLocalSphericalCharacter D₀ H hB ω' (.inl v)) := by
  let := Dv.topology
  let χ := kpLocalSphericalCharacter D₀ H hB ω' (.inl v)
  let S : (σv).Extension → ℂ := fun x =>
    kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v)) χ ((e).symm x)
  let L : OpenSubgroup (σv).Extension := ⟨Dv.lift.range, hDv.compact_open.2⟩
  have helev {x : (σv).Extension} (hx : x ∈ Dv.lift.range) :
      (e).symm x ∈ (D₀).liftedLevel (.inl v) := by
    rw [← kpFinitePlaceCoverEquiv_map_liftedLevel hζ c hc ρ hJ s hs v hv Dv hDv hLift] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (e).symm (e y) ∈ _
    rwa [MulEquiv.symm_apply_apply]
  have hmul := kpLocalSphericalVector_mul D₀ hA (.inl v) χ hv hH hχ
  have hU : ∀ u ∈ kpWhittakerSubgroup σv Dv hnv, ∀ y, S (u * y) = S y := by
    intro u hu y
    have hu' := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu
    simpa only [S, map_mul, Subgroup.coe_one, one_mul, mul_one, map_one, Units.val_one]
      using hmul 1 ⟨_, hu'⟩ 1 ((e).symm y)
  have hL : ∀ (k : L) (y : (σv).Extension), S (y * k) = S y := by
    intro k y
    simpa only [S, map_mul, Subgroup.coe_one, one_mul, map_one, Units.val_one]
      using hmul 1 1 ⟨_, helev k.property⟩ ((e).symm y)
  have hΩ (a : P.subgroup) (y : (σv).Extension) :
      S (a.val.val * y) = (((kpTorusHalfModulus σv Dv hnv a : ℝ≥0) : ℝ) : ℂ) *
        (P.character a : ℂ) * S y := by
    let b : H (.inl v) := ⟨_, hPmap a⟩
    let j := kpLocalSubgroupEmbedding D₀ H (.inl v) b
    have heq : (j : (D₀).cocycle.Extension) = jv a.val.val := rfl
    have hh := borelHalfModulus_kpFinitePlaceAdelicEmbedding_eq_kpTorusHalfModulus hζ c hc ρ
      hJ s hs v Dv a.val (heq ▸ hB j.property)
    have hχa : (χ b : ℂ) = (P.character a : ℂ) *
        (((kpTorusHalfModulus σv Dv hnv a : ℝ≥0) : ℝ) : ℂ) := by
      rw [coe_kpLocalSphericalCharacter, hPchar a]
      exact congrArg (fun z : ℂ => _ * z) hh
    have h := hmul b 1 1 ((e).symm y)
    rw [hχa, mul_comm (P.character a : ℂ)] at h
    simpa only [S, b, map_mul, Subgroup.coe_mk, Subgroup.coe_one, mul_one] using h
  obtain ⟨f, hf⟩ := P.exists_scalarValue_eq hnv S hU hΩ L hL
  have hfixed : f ∈ fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range := by
    intro k
    apply P.scalarValue_injective hnv
    funext x
    change P.scalarValue hnv ((P.principalSeries hnv).obj.representation k.val f) x =
      P.scalarValue hnv f x
    rw [P.scalarValue_action hnv, hf]
    exact hL ⟨k.val, k.property⟩ x
  let f₀ : fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range := ⟨f, hfixed⟩
  let f₁ := kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP
  have hf₀ : P.scalarValue hnv f₀.val 1 = 1 := by
    change P.scalarValue hnv f 1 = 1
    rw [hf]
    change kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v)) χ ((e).symm 1) = 1
    rw [map_one]
    exact kpLocalSphericalVector_one D₀ hA (.inl v) χ hv hH hχ
  obtain ⟨_, _, huniq⟩ := KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σv Dv hnv
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v)
    (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v) (kpFinitePlaceHilbertPairing_swap hζ v)
    (Nat.zero_lt_succ m) hDv P hP
  have hff : f₁ = f₀ := (huniq f₁ (kpFinitePlaceNormalizedSphericalVector_scalarValue_one
    hζ c hc ρ hcoeff v Dv hDv P hP)).trans (huniq f₀ hf₀).symm
  funext x
  change P.scalarValue hnv f₁.val (e x) = _
  rw [hff]
  change P.scalarValue hnv f (e x) = _
  rw [hf]
  simp only [S, χ, MulEquiv.symm_apply_apply]

end Langlands.KazhdanPatterson
