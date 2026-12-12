import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningEntire
import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsReduction

/-! # Entire regularization of finite-place star sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open _root_.MeasureTheory NumberField IsDedekindDomain KTheory ValuativeRel
open Langlands.GeneralLinear Langlands.Global Langlands.KTheory PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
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
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (v : Langlands.Global.FinitePlace K)

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
set_option hygiene false in
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
set_option hygiene false in
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "qᵥ" => (Sum.inl v : KTheory.NumberFieldPlace K)
set_option hygiene false in
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero (n := n) v
set_option hygiene false in
local notation "hπᵥ" => kpFiniteUniformizer_isUniformizingElement v
set_option hygiene false in
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

include hcoeff in
set_option maxHeartbeats 800000 in
private theorem kpFinitePlace_twist_centralCharacter
    (B : LocalSplitData (projection Cᵥ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)}
    (P : KPPrincipalSeriesCharacter Cᵥ B ε)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω)
    (ν : Fin (m + 1) → ℂ) :
    (KPPrincipalSeriesCharacter.unramifiedTwist hπᵥ Cᵥ B P
      (fun i => kpFiniteHeightParameter v (ν i))).centralCharacter =
      kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v (kpEisensteinTwist D₀ c ν ω) := by
  apply MonoidHom.ext
  intro t
  let j := kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t
  let d := kpPowerCenterCoordinates D₀ c j
  let z := fun i => kpFiniteHeightParameter v (ν i)
  have hd : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ j) d := by
    rw [← kpPowerCenterCoordinates_spec D₀ c j]
    refine ⟨_, 1, ⟨(mul_one _).symm, (borelDiagonal K (m + 1) d).property, one_mem _⟩, fun i => ?_⟩
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, d]
  have h := kpFinitePlaceUnramifiedHeight v D₀ ν ((eᵥ).symm t.val.val)
  change borelIwasawaHeightCharacter ν (kpNumberFieldAdelicProjection D₀ j) =
    (kpUnramifiedIwasawaMultiplier hπᵥ z ((eᵥ).symm t.val.val).right : ℂ) at h
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hd,
    kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v] at h
  have ht := kpUnramifiedIwasawaMultiplier_diagonalUnits_mul hπᵥ z (kpTorusCoordinates Cᵥ t.val) 1
  rw [mul_one, diagonalUnits_kpTorusCoordinates Cᵥ t.val,
    kpUnramifiedIwasawaMultiplier_one, mul_one] at ht
  apply Units.ext
  change (P.centralCharacter t : ℂ) * (kpUnramifiedTorusCharacter hπᵥ Cᵥ z t.val : ℂ) =
    (kpEisensteinTwist D₀ c ν ω j : ℂ)
  rw [hω, kpEisensteinTwist_apply]
  exact congrArg (fun b : ℂ => (ω j : ℂ) * b) ((congrArg Units.val ht).symm.trans h.symm)

set_option maxHeartbeats 800000 in
private theorem norm_kpFinitePlace_twistedRoot_uniformizer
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
  rw [kpFiniteUniformizer_map, HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    (neg_neg_of_pos hk)

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in Filter.cofinite,
    IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hlocal : IsLocalHomeomorph (projection ((D₀).localCocycle qᵥ)))
  (H : ∀ q, Subgroup ((D₀).localCocycle q).Extension)
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  {σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension}
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
  (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
  {l : Fin (m + 1) → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
  (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
  (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
  (hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
  (hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
  {χStar : kpAdelicLocalProduct D₀ H →* ℂˣ}
  (hStar : IsKPStarCharacter D₀ c σ _ hcH ω χStar)

include hcoeff hOpen hlocal hH hε hω hl hχ hStar in
set_option maxHeartbeats 1500000 in
/-- The finite-place integral of a smooth star section has an entire numerator with the
reciprocal Hecke factors of the inverted roots. -/
theorem kpFinitePlaceStarIntertwiningEntire
    (μ : @Measure Fᵥ (borel _)) (hμ : letI : MeasurableSpace Fᵥ := borel _; μ.IsAddHaarMeasure)
    (w : Equiv.Perm (Fin (m + 1))) (a x : (D₀).RestrictedLocalCovers)
    (hg : projection Cᵥ (((eᵥ) (a qᵥ))⁻¹) = permutation (m + 1) Fᵥ w)
    {φ : ((D₀).localCocycle qᵥ).Extension → ℂ}
    (hφ : φ ∈ kpLocalInducedFunctions D₀ hA qᵥ (H qᵥ)
      (kpLocalSphericalCharacter D₀ H hB χStar qᵥ)) :
    letI : MeasurableSpace Fᵥ := borel _
    ∃ G : (Fin (m + 1) → ℂ) → ℂ, Differentiable ℂ G ∧
      ∀ ν : Fin (m + 1) → ℂ,
        (∀ p ∈ permutationInversions (m + 1) w, l p.2 + (ν p.2).re < l p.1 + (ν p.1).re) →
        let F := kpIntertwiningLocalFactor D₀ hA ν w a x qᵥ φ
        let μ₀ := Measure.pi fun _ : permutationInversions (m + 1) w⁻¹ => μ
        Integrable F μ₀ ∧ G ν = (∏ p ∈ permutationInversions (m + 1) w,
          (1 - HeckeEulerProduct.coeff (χ p.1 p.2) v (n * (ν p.1 - ν p.2)))) * ∫ b, F b ∂μ₀ := by
  let : MeasurableSpace Fᵥ := borel _
  obtain ⟨B, hhomeo⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v hlocal
  let : TopologicalSpace (Cᵥ).Extension := B.topology
  have hcont : Continuous (eᵥ).symm := by
    have he : ((eᵥ).symm : _ → _) = (hhomeo.homeomorph eᵥ).symm := by
      funext y
      apply (eᵥ).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hhomeo.homeomorph eᵥ).apply_symm_apply y).symm
    rw [he]
    exact (hhomeo.homeomorph eᵥ).continuous_symm
  let P := starPrincipalSeriesCharacter (Dσ := B) (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH (mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v)
    hOpen hcont χStar hStar.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hStar)
  have hHP (a : P.subgroup) : (eᵥ).symm a.val.val ∈ H qᵥ := a.property
  have hchar (a : P.subgroup) :
      (kpBorelHalfModulus B hnᵥ a : ℂ) * (P.character a : ℂ) =
        (kpLocalSphericalCharacter D₀ H hB χStar qᵥ ⟨_, hHP a⟩ : ℂ) := by
    rw [coe_kpLocalSphericalCharacter]
    exact (congrArg (· * (P.character a : ℂ)) (kpBorelHalfModulus_eq_borelHalfModulus hζ c hc
      ρ hJ s hs v B a.val _)).trans (mul_comm _ _)
  obtain ⟨f, hf⟩ := exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm hζ c hc ρ hJ s hs v
    B hhomeo P hHP hchar hφ
  have hscalar : (fun y => P.scalarValue hnᵥ f (eᵥ y)) = φ := by
    funext y
    rw [hf]
    exact congrArg φ ((eᵥ).symm_apply_apply y)
  have hcenter : P.centralCharacter =
      kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω := by
    apply MonoidHom.ext
    intro t
    exact hStar.2.1 (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t)
  let Hᵥ := kpFinitePlaceHilbertPairing hζ v
  let hpow := kpFinitePlace_rootsOfUnity_pow (n := n) v
  obtain ⟨G, hG, hval⟩ := kpFinitePlaceIntertwiningEntire_of_scalarValue D₀ hA v Cᵥ hnᵥ B
    P eᵥ Hᵥ c hpow hdiagᵥ (kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs) μ hμ w a x hg f
  refine ⟨G, hG, fun ν hν => ?_⟩
  let z := fun i => kpFiniteHeightParameter v (ν i)
  let χν := kpUnramifiedRootCharacters hπᵥ P Hᵥ c hpow hdiagᵥ z
  have hroot (i j : Fin (m + 1)) (hij : i < j) : χν i j =
      kpFiniteHeckeComponent v (χ i j * HeckeCharacter.normPower K (n * (ν i - ν j))) := by
    have htwist := kpFinitePlace_twist_centralCharacter hζ c hc ρ hJ s hs hcoeff v B P hcenter ν
    refine (kpFinitePlace_rootPowerCharacter_eq_adelic hζ c hc ρ hJ s hs hcoeff v _
      (kpEisensteinTwist D₀ c ν ω)
      (fun t _ => DFunLike.congr_fun htwist t) hij.ne).trans ?_
    exact kpFinitePlaceAdelicPowerRootCharacter_twist_eq_finiteHeckeComponent
      hζ c hc ρ hJ s hs hcoeff v ω ν hij.ne (hχ i j hij)
  have hchamber : z ∈ kpUnramifiedConvergenceChamber hπᵥ P Hᵥ c hpow hdiagᵥ w := by
    intro p hp
    have hlt := ((mem_permutationInversions_iff _ _ _).mp hp).1
    change ‖(χν p.1 p.2 (kpFiniteUniformizer v) : ℂ)‖ < 1
    rw [hroot p.1 p.2 hlt]
    exact norm_kpFinitePlace_twistedRoot_uniformizer hζ c hc ρ hJ s hs v hl ν hlt.ne
      (hχ _ _ hlt) (hν p hp)
  have hfactor : kpIntertwiningRegularizingFactor (kpFiniteUniformizer v) w χν =
      ∏ p ∈ permutationInversions (m + 1) w, (1 - HeckeEulerProduct.coeff
        (χ p.1 p.2) v (n * (ν p.1 - ν p.2))) := by
    unfold kpIntertwiningRegularizingFactor
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hroot p.1 p.2 ((mem_permutationInversions_iff _ _ _).mp hp).1,
      kpFiniteHeckeComponent, kpInverseTateFactor_finiteCompletion, finiteTateFactor_mul_normPower,
      zero_add, HeckeEulerProduct.lFactor_eq, inv_inv]
  have h := hval ν hchamber
  dsimp only at h ⊢
  erw [hscalar] at h
  exact ⟨h.1, h.2.trans (congrArg (· * _) hfactor)⟩

end Langlands.KazhdanPatterson.WeilHilbertSymbol
