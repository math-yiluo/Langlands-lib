import Langlands.Covering.KazhdanPatterson.KPFiniteCanonicalSimpleInverse
import Langlands.Covering.KazhdanPatterson.KPFiniteInverseScale
import Langlands.Covering.KazhdanPatterson.KPFiniteNormalizedSelectedIntegral
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace

/-! # The finite normalized simple inverse in selected Haar coordinates -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open IsDedekindDomain KTheory ValuativeRel _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeEulerProduct
open GeneralLinear (permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K, (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker
    →* rootsOfUnity n K)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : FinitePlace K)

set_option hygiene false

local notation "Fᵥ" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hAᵥ" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v
local notation "V" => (Fin (m + 1) → ℂ)
local notation "zᵥ" ν:arg => (fun k => kpFiniteHeightParameter v (ν k))
local notation "gap" i:arg ν:arg => ((n : ℂ) * (ν (Fin.castSucc i) - ν (Fin.succ i)))

private local instance (v : FinitePlace K) :
    MeasurableSpace (AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)) := borel _
private local instance (v : FinitePlace K) : MeasurableSpace (FiniteCompletion K v) := borel _

variable (B : LocalSplitData (projection Cᵥ))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
  (i : Fin m)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Zᵥ" => kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
local notation "w" => simpleSwap i
local notation "swap" ν:arg => (fun j => ν ((simpleSwap i).symm j))
local notation "twist" X:arg ν:arg =>
  KPPrincipalSeriesCharacter.unramifiedTwist hϖᵥ Cᵥ B X (zᵥ ν)

private def flatScalarValue (X : KPPrincipalSeriesCharacter Cᵥ B ε) (ν : V) :
    letI := B.topology
    (X.principalSeries hnᵥ).obj → (Cᵥ).Extension → ℂ :=
  fun f => (twist X ν).scalarValue hnᵥ (X.unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f)

local notation "sectionValue" X:arg ν:arg f:arg =>
  flatScalarValue hζ c hc ρ v B X ν f

variable (μ : Measure (FiniteCompletion K v))
  {g : (Cᵥ).Extension} (hg : projection Cᵥ g = permutation (m + 1) Fᵥ w)
  (hg' : projection Cᵥ g⁻¹ = permutation (m + 1) Fᵥ w)
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (χ : HeckeCharacter K)

local notation "μᵥ" => kpFiniteSelectedHaar v μ
local notation "hμᵥ" => kpFiniteSelectedHaar_isAddHaarMeasure v μ
local notation "exᵥ" => kpRegularizedFamiliesExist hϖᵥ hnᵥ Hᵥ c hAᵥ hdiagᵥ μᵥ
local notation "Z" => P.weylTwist hg
local notation "den" X:arg ν:arg =>
  kpIntertwiningNormalizingDenominator (kpFiniteUniformizer v) w
    (kpUnramifiedRootCharacters hϖᵥ X Hᵥ c hAᵥ hdiagᵥ (zᵥ ν))
local notation "normalized" X:arg ha:arg ξ:arg ν:arg =>
  kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B X i μᵥ hμᵥ ha ξ ν
local notation "value" X:arg ha:arg ξ:arg ν:arg φ:arg =>
  (normalized X ha ξ ν) φ
local notation "mass" => (μᵥ (FML.ringOfIntegers Fᵥ : Set Fᵥ)).toReal
local notation "T" => CompletionPadic.topologicalData v
local notation "inverseScale" =>
  (((μ (v.adicCompletionIntegers K)).toReal : ℂ) ^ 2 *
    (‖(n : FiniteCompletion K v)‖ : ℂ) /
    ((T).residueCardinality : ℂ) ^ (T).multiplicativeConductor (χ.finiteComponent v))

private theorem inverseScale_eq
    (hcenter : P.centralCharacter = Zᵥ ω)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ) :
    ((kpIntertwiningNormalizationScale hnᵥ P Hᵥ c hAᵥ hdiagᵥ mass w) ^ 2)⁻¹ = inverseScale := by
  let := B.topology
  have hone : (zᵥ (0 : V)) = 1 := by
    funext j
    apply Units.ext
    simp [kpFiniteHeightParameter]
  have hzero := kpFinitePlaceFlatTwist_rootCharacter hζ c hc ρ hcoeff hJ s hs v B P
    ω hcenter (0 : V) (simpleSwap_castSucc_ne_succ i) hχ
  rw [hone, kpUnramifiedRootCharacters_one] at hzero
  have hgap₀ : gap i (0 : V) = 0 := by simp
  have hχ₁ : χ * (1 : HeckeCharacter K) = χ := by
    apply ContinuousMonoidHom.ext
    intro t
    exact mul_one (χ t)
  rw [hgap₀, HeckeCharacter.normPower_zero, hχ₁] at hzero
  let ξ := kpRootPowerCharacter Cᵥ Hᵥ c n hAᵥ hdiagᵥ P.centralCharacter i.castSucc i.succ
  have hξ : Continuous ξ := continuous_kpRootPowerCharacter Cᵥ Hᵥ c hAᵥ hdiagᵥ B hnᵥ
    P.centralCharacter (P.continuous_character.comp (continuous_subtype_val.subtype_mk _)) _ _
  have hscale : kpIntertwiningNormalizationScale hnᵥ P Hᵥ c hAᵥ hdiagᵥ mass w =
      (kpIntertwiningConductorScale n mass ξ hξ : ℂ) :=
    kpIntertwiningNormalizationScale_simpleReflection hnᵥ Hᵥ c hAᵥ hdiagᵥ
      (show i.castSucc.val + 1 = i.succ.val by simp) P mass hξ
  have hscale' (η : Fᵥˣ →* ℂˣ) (hη : Continuous η) (he : ξ = η) :
      (kpIntertwiningConductorScale n mass ξ hξ : ℂ) = (kpIntertwiningConductorScale n mass η hη : ℂ) := by
    subst η
    rfl
  rw [hscale, hscale' _ (hzero ▸ hξ) hzero]
  exact kpFiniteInverseScale v n μ χ (hzero ▸ hξ)

variable [μ.IsAddHaarMeasure]

private theorem canonicalQuotient_eq_normalized (X : KPPrincipalSeriesCharacter Cᵥ B ε)
    {a : (Cᵥ).Extension} (ha : projection Cᵥ a = permutation (m + 1) Fᵥ w)
    (η : V) (ξ : HeckeCharacter K) (φ : (Cᵥ).Extension → ℂ)
    (hd : den X η = 1 - coeff ξ v (gap i η + 1)) :
    kpCanonicalScalarQuotient hμᵥ exᵥ X ha (zᵥ η) φ = value X ha ξ η φ := by
  unfold kpCanonicalScalarQuotient
  rw [hd]
  funext y
  simp only [kpFiniteNormalizedScalarSimple, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

private theorem shiftedDenominators_eq
    (hcenter : P.centralCharacter = Zᵥ ω)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ) (ν : V) :
    den P ν = 1 - coeff χ v (gap i ν + 1) ∧
      den (Z) (swap ν) = 1 - coeff χ⁻¹ v (gap i (swap ν) + 1) ∧
      gap i (swap ν) = -(gap i ν) := by
  have hgap : gap i (swap ν) = -(gap i ν) := by
    change (n : ℂ) * (ν ((w).symm i.castSucc) - ν ((w).symm i.succ)) = _
    rw [simpleSwap, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hroot (η : V) := kpFinitePlaceFlatTwist_rootCharacter hζ c hc ρ hcoeff hJ s hs v B P
    ω hcenter η (simpleSwap_castSucc_ne_succ i) hχ
  have hroot' := kpUnramifiedRootCharacters_weylTwist_simpleReflection hϖᵥ Hᵥ c hAᵥ hdiagᵥ P
    (k := i.castSucc) (k' := i.succ) hg (zᵥ ν)
  change kpUnramifiedRootCharacters hϖᵥ (Z) Hᵥ c hAᵥ hdiagᵥ (zᵥ (swap ν)) i.castSucc i.succ = _ at hroot'
  have hneg : HeckeCharacter.normPower K (-(gap i ν)) = (HeckeCharacter.normPower K (gap i ν))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← HeckeCharacter.normPower_add, neg_add_cancel, HeckeCharacter.normPower_zero]
  have hcharInv (η : HeckeCharacter K) : kpFiniteHeckeComponent v η⁻¹ = (kpFiniteHeckeComponent v η)⁻¹ := by
    ext x
    rfl
  have hinv : (χ * HeckeCharacter.normPower K (gap i ν))⁻¹ =
      χ⁻¹ * HeckeCharacter.normPower K (gap i (swap ν)) := by
    rw [hgap, hneg]
    apply ContinuousMonoidHom.ext
    intro t
    exact mul_inv (χ t) (HeckeCharacter.normPower K (gap i ν) t)
  rw [hroot ν, ← hcharInv, hinv] at hroot'
  have hden : den P ν = 1 - coeff χ v (gap i ν + 1) := by
    rw [kpIntertwiningNormalizingDenominator, kpIntertwiningRegularizingFactor,
      permutationInversions_simpleSwap, Finset.prod_singleton, hroot ν]
    exact (kpFiniteTwistedTateDenominators v χ (gap i ν)).2
  have hden' : den (Z) (swap ν) = 1 - coeff χ⁻¹ v (gap i (swap ν) + 1) := by
    rw [kpIntertwiningNormalizingDenominator, kpIntertwiningRegularizingFactor,
      permutationInversions_simpleSwap, Finset.prod_singleton, hroot']
    exact (kpFiniteTwistedTateDenominators v χ⁻¹ (gap i (swap ν))).2
  exact ⟨hden, hden', hgap⟩

private theorem transportInverseWitness {E W : Type*}
    (output : W → E) (forward reverse scale : E → E) {φ₀ φ : E}
    (hφ : φ₀ = φ) (x : W) (h₁ : output x = forward φ₀)
    (h₂ : reverse (output x) = scale φ₀) :
    ∃ y, output y = forward φ ∧ reverse (output y) = scale φ := by
  subst φ
  exact ⟨x, h₁, h₂⟩

/-- The selected finite rank-one continuations for opposite lifts compose to the
inverse conductor scale on their common strip. The forward value is the scalar
value of the flat twist of a vector in the Weyl-transformed principal series. -/
def KPFiniteNormalizedSimpleInverseStatement (β : ℝ) : Prop :=
  P.centralCharacter = Zᵥ ω →
  IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ →
  (∀ t : Ideles K, ‖(χ.onIdeles t : ℂ)‖ =
    ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β) →
  letI := B.topology
  ∀ (ν : V) (f : (P.principalSeries hnᵥ).obj),
    -1 < β + (gap i ν).re → β + (gap i ν).re < 1 →
    ∃ f' : ((Z).principalSeries hnᵥ).obj,
      sectionValue (Z) (swap ν) f' = value P hg χ ν (sectionValue P ν f) ∧
      value (Z) hg' (χ⁻¹) (swap ν) (sectionValue (Z) (swap ν) f') =
        inverseScale • sectionValue P ν f

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency true in
theorem kpFiniteNormalizedSimpleInverse {β : ℝ} :
    KPFiniteNormalizedSimpleInverseStatement hζ c hc ρ hcoeff hJ s hs v B P i μ hg hg' ω χ β := by
  let := B.topology
  intro hcenter hχ hnorm ν f hleft hright
  have hnorm' (t : Ideles K) : ‖((χ⁻¹).onIdeles t : ℂ)‖ =
      ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ (-β) := by
    change ‖((χ.onIdeles t)⁻¹ : ℂˣ).val‖ = _
    rw [Units.val_inv_eq_inv_val, norm_inv, hnorm, Real.rpow_neg (IdeleAbsoluteValue.full_pos K t).le]
  obtain ⟨hden, hden', hgap⟩ := shiftedDenominators_eq hζ c hc ρ hcoeff hJ s hs v B P i hg
    ω χ hcenter hχ ν
  have hD : den P ν ≠ 0 := by
    rw [hden]
    apply finiteEulerDenominator_ne_zero_of_norm_onIdeles hnorm v
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hD' : den (Z) (swap ν) ≠ 0 := by
    rw [hden']
    apply finiteEulerDenominator_ne_zero_of_norm_onIdeles hnorm' v
    rw [Complex.add_re, Complex.one_re, hgap, Complex.neg_re]
    linarith
  obtain ⟨ζ, hζv⟩ := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hpr : IsPrimitiveRoot ζ n := (mem_primitiveRoots (Nat.pos_of_ne_zero (NeZero.ne n))).mp hζv
  let u₀ := P.unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f
  let φ := (twist P ν).scalarValue hnᵥ u₀
  obtain ⟨u, hu, hcomp⟩ := kpFiniteCanonicalSimpleInverse hμᵥ exᵥ P i hg hg' hpr
    (kpFinitePlaceHilbertPairing_swap hζ v) (kpFinitePlaceHilbertPairing_radical hζ v)
    (zᵥ ν) u₀ hD hD'
  let ψ := (twist (Z) (swap ν)).scalarValue hnᵥ u
  let output : ((Z).principalSeries hnᵥ).obj → (Cᵥ).Extension → ℂ :=
    flatScalarValue hζ c hc ρ v B (Z) (swap ν)
  let reverse : ((Cᵥ).Extension → ℂ) → (Cᵥ).Extension → ℂ :=
    normalized (Z) hg' (χ⁻¹) (swap ν)
  let forward : ((Cᵥ).Extension → ℂ) → (Cᵥ).Extension → ℂ :=
    normalized P hg χ ν
  let scaleValue (x : (Cᵥ).Extension → ℂ) : (Cᵥ).Extension → ℂ := inverseScale • x
  let f' : ((Z).principalSeries hnᵥ).obj :=
    ((Z).unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ (swap ν))).symm u
  have hf' : output f' = ψ := by
    dsimp only [output, flatScalarValue, f', ψ]
    rw [LinearEquiv.apply_symm_apply]
  have hq := canonicalQuotient_eq_normalized hζ c hc ρ hcoeff v B (ε := ε) i μ
  have hscale := inverseScale_eq hζ c hc ρ hcoeff hJ s hs v B P i μ ω χ hcenter hχ
  let canonical := kpCanonicalScalarQuotient hμᵥ exᵥ P hg (zᵥ ν)
  have hcanonical : ψ = canonical φ := hu
  have hq₁ : canonical φ = forward φ := hq P (a := g) hg ν χ φ hden
  have hforward : ψ = forward φ := Eq.trans hcanonical hq₁
  have hbackward : reverse ψ = scaleValue φ := by
    have hrev := hq (Z) (a := g⁻¹) hg' (swap ν) χ⁻¹ ψ hden'
    have hscaleValue := congrArg (fun a : ℂ => a • φ) hscale
    exact hrev.symm.trans (hcomp.trans hscaleValue)
  have h₁ : output f' = forward φ := hf'.trans hforward
  have h₂ : reverse (output f') = scaleValue φ := (congrArg reverse hf').trans hbackward
  have hφ : φ = sectionValue P ν f := by
    dsimp only [φ, u₀, flatScalarValue]
  have hex := transportInverseWitness output forward reverse scaleValue
    (φ₀ := φ) (φ := sectionValue P ν f) hφ f' h₁ h₂
  -- The kernel compares the proof-irrelevant Haar arguments without unfolding the continuations.
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getLocalDeclFromUserName `hex).toExpr

end Langlands.KazhdanPatterson.WeilHilbertSymbol
