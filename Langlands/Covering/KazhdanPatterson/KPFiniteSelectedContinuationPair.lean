import Langlands.Covering.KazhdanPatterson.KPFiniteNormalizedSimpleInverse
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalContinuation

/-! # The pair of finite selected local continuations -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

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
set_option quotPrecheck false

local notation "Fᵥ" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Zᵥ" => kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v
local notation "V" => (Fin (m + 1) → ℂ)
local notation "zᵥ" ν:arg => (fun k => kpFiniteHeightParameter v (ν k))
local notation "q" => (Sum.inl v : NumberFieldPlace K)
local notation "L" => (D₀).RestrictedLocalCovers
local notation "E₀" => ((D₀).localCocycle q).Extension
local notation "aPow" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

private local instance (v : FinitePlace K) :
    MeasurableSpace (AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)) := borel _
private local instance (v : FinitePlace K) : MeasurableSpace (FiniteCompletion K v) := borel _

variable (B : LocalSplitData (projection Cᵥ))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
  (i : Fin m) {S : Finset (FinitePlace K)} (hv : v ∈ S)
  (μ : Measure (FiniteCompletion K v)) [μ.IsAddHaarMeasure]

local notation "w" => simpleSwap i
local notation "z" => (fun ν : V => (n : ℂ) * (ν i.castSucc - ν i.succ))
local notation "μᵥ" => kpFiniteSelectedHaar v μ
local notation "hμᵥ" => kpFiniteSelectedHaar_isAddHaarMeasure v μ
local notation "den" χ:arg => (fun t => 1 - coeff χ v t)
local notation "weight" ν:arg y:arg => kpLocalHeightCharacter D₀ ν q y
local notation "kernel" b:arg φ:arg =>
  (fun ν x => kpAdjacentSelectedLocalKernel D₀ aPow S ν w b x
    (kpSelectedFiniteCoverPlace ⟨v, hv⟩) φ)
local notation "twisted" X:arg ν:arg f:arg =>
  (KPPrincipalSeriesCharacter.unramifiedTwist hϖᵥ Cᵥ B X (zᵥ ν)).scalarValue hnᵥ
    ((X).unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f)

/-- The lift used by the finite local integral, obtained by inverting the selected coordinate
of the restricted representative and transporting to the Hilbert-symbol cover. -/
def kpFiniteSelectedWeylLift (b : L) : (Cᵥ).Extension :=
  (eᵥ (b q))⁻¹

local notation "liftAt" b:arg => kpFiniteSelectedWeylLift hζ c hc ρ hJ s hs v b

private def selectedValue (X : KPPrincipalSeriesCharacter Cᵥ B ε)
    {g : (Cᵥ).Extension} (hg : projection Cᵥ g = permutation (m + 1) Fᵥ w)
    (χ : HeckeCharacter K) (f : letI := B.topology; (X.principalSeries hnᵥ).obj) :
    V → E₀ → ℂ :=
  fun ν y => letI := B.topology
    kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B X i μᵥ hμᵥ hg χ ν
      (twisted X ν f) (eᵥ y)

local notation "value" X:arg hg:arg χ:arg f:arg =>
  selectedValue hζ c hc ρ hcoeff hJ s hs v B i μ X hg χ f

private theorem selectedValue_congr (X : KPPrincipalSeriesCharacter Cᵥ B ε)
    {g g' : (Cᵥ).Extension}
    (hg : projection Cᵥ g = permutation (m + 1) Fᵥ w)
    (hg' : projection Cᵥ g' = permutation (m + 1) Fᵥ w) (he : g = g')
    (χ : HeckeCharacter K) (f : letI := B.topology; (X.principalSeries hnᵥ).obj) :
    value X hg χ f = value X hg' χ f := by
  subst g'
  rfl

private theorem selectedValue_isContinuation (X : KPPrincipalSeriesCharacter Cᵥ B ε)
    (b : L) (hb : projection Cᵥ (liftAt b) = permutation (m + 1) Fᵥ w)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (χ : HeckeCharacter K) (β : ℝ)
    (hcenter : X.centralCharacter = Zᵥ ω)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ)
    (hnorm : ∀ t : Ideles K, ‖(χ.onIdeles t : ℂ)‖ =
      ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β)
    (f : letI := B.topology; (X.principalSeries hnᵥ).obj) (φ : E₀ → ℂ)
    (hφ : letI := B.topology; ∀ y, φ y = X.scalarValue hnᵥ f (eᵥ y)) :
    IsKPSelectedLocalContinuation μ z β (den χ) (value X hb χ f) (fun x : L => x q)
      (kernel b φ) := by
  constructor
  · intro y
    exact differentiableOn_kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B X i
      μᵥ hμᵥ hb χ hnorm f (eᵥ y)
  · intro ν hν x
    obtain ⟨hm, hi, he⟩ := kpFiniteNormalizedSelectedIntegral hζ c hc ρ hcoeff hJ s hs v B X i
      hv μ b x hb ω χ β hcenter hχ hnorm f φ hφ ν hν
    have hne : (den χ) (z ν + 1) ≠ 0 := by
      apply finiteEulerDenominator_ne_zero_of_norm_onIdeles hnorm v
      rw [Complex.add_re, Complex.one_re]
      linarith
    refine ⟨hm, hi, ?_⟩
    rw [mul_comm]
    exact (eq_div_iff hne).mp he

private theorem projection_inverseLift {g : (Cᵥ).Extension}
    (hg : projection Cᵥ g = permutation (m + 1) Fᵥ w) :
    projection Cᵥ g⁻¹ = permutation (m + 1) Fᵥ w := by
  have hw : (w).symm = w := Equiv.symm_swap _ _
  exact (map_inv (projection Cᵥ) g).trans ((congrArg Inv.inv hg).trans
    ((GeneralLinear.permutation_inv (m + 1) Fᵥ w).trans (congrArg (permutation (m + 1) Fᵥ) hw)))

private theorem selectedLift_inverse (b : L) :
    liftAt (b⁻¹) = (liftAt b)⁻¹ := by
  simp only [kpFiniteSelectedWeylLift, RestrictedProduct.inv_apply, map_inv]

private theorem norm_onIdeles_inv {ξ : HeckeCharacter K} {β : ℝ}
    (hnorm : ∀ t : Ideles K, ‖(ξ.onIdeles t : ℂ)‖ =
      ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β) (t : Ideles K) :
    ‖((ξ⁻¹).onIdeles t : ℂ)‖ = ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ (-β) := by
  change ‖((ξ.onIdeles t)⁻¹ : ℂˣ).val‖ = _
  rw [Units.val_inv_eq_inv_val, norm_inv, hnorm, Real.rpow_neg (IdeleAbsoluteValue.full_pos K t).le]

variable (a : L) (hg : projection Cᵥ (liftAt a) = permutation (m + 1) Fᵥ w)
  (ω ω' : kpPowerCenterPreimage D₀ c →* ℂˣ) (χ : HeckeCharacter K) (β : ℝ)

local notation "P'" => P.weylTwist hg
local notation "T" => CompletionPadic.topologicalData v
local notation "scale" =>
  ((‖(n : FiniteCompletion K v)‖ : ℂ) /
    ((T).residueCardinality : ℂ) ^ (T).multiplicativeConductor (χ.finiteComponent v))

set_option maxHeartbeats 30000 in
private theorem scalarValue_twist_at (X : KPPrincipalSeriesCharacter Cᵥ B ε)
    (ν : V) (f : letI := B.topology; (X.principalSeries hnᵥ).obj) (y : E₀) :
    letI := B.topology
    (twisted X ν f) (eᵥ y) = weight ν y * X.scalarValue hnᵥ f (eᵥ y) := by
  let := B.topology
  have h : (kpUnramifiedIwasawaMultiplier hϖᵥ (zᵥ ν) (eᵥ y).right : ℂ) = weight ν y := by
    rw [kpFinitePlaceCoverEquiv_right]
    exact (kpFinitePlaceUnramifiedHeight v D₀ ν y).symm
  exact (X.unramifiedSectionEquiv_scalarValue hϖᵥ hnᵥ (zᵥ ν) f (eᵥ y)).trans
    (congrArg (fun t : ℂ => t * X.scalarValue hnᵥ f (eᵥ y)) h)

set_option maxHeartbeats 60000 in
set_option backward.isDefEq.respectTransparency true in
private theorem selectedValue_inverseAt
    {g : (Cᵥ).Extension} (hg : projection Cᵥ g = permutation (m + 1) Fᵥ w)
    (hg' : projection Cᵥ g⁻¹ = permutation (m + 1) Fᵥ w)
    (hcenter : P.centralCharacter = Zᵥ ω)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ)
    (hnorm : ∀ t : Ideles K, ‖(χ.onIdeles t : ℂ)‖ =
      ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β)
    (hmass : μ (v.adicCompletionIntegers K) = 1)
    (ν : V) (hlow : -1 < β + (z ν).re) (hhigh : β + (z ν).re < 1)
    (f : letI := B.topology; (P.principalSeries hnᵥ).obj) :
    letI := B.topology
    let ν' := kpWeylParameter w ν
    ∃ f' : ((P').principalSeries hnᵥ).obj,
      (∀ y, (weight ν' y)⁻¹ * (value P hg χ f) ν y = (P').scalarValue hnᵥ f' (eᵥ y)) ∧
      ∀ y, (value P' hg' (χ⁻¹) f') ν' y = scale * (weight ν y * P.scalarValue hnᵥ f (eᵥ y)) := by
  let := B.topology
  let ν' := kpWeylParameter w ν
  let forward := kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B P i μᵥ hμᵥ hg χ ν
  let reverse := kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B (P') i μᵥ hμᵥ hg' (χ⁻¹) ν'
  let massScale := (((μ (v.adicCompletionIntegers K)).toReal : ℂ) ^ 2 *
    (‖(n : FiniteCompletion K v)‖ : ℂ) /
    ((T).residueCardinality : ℂ) ^ (T).multiplicativeConductor (χ.finiteComponent v))
  have hex : ∃ f' : ((P').principalSeries hnᵥ).obj,
      (twisted P' ν' f') = forward (twisted P ν f) ∧
      reverse (twisted P' ν' f') = massScale • (twisted P ν f) := by
    have hinv := kpFiniteNormalizedSimpleInverse hζ c hc ρ hcoeff hJ s hs v B P i μ
      hg hg' ω χ (β := β) hcenter hχ hnorm ν
    -- Check the application with the chosen local topology in the kernel.
    run_tac Lean.Elab.Tactic.withMainContext do
      let terms ← #[`hinv, `f, `hlow, `hhigh].mapM fun name =>
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkAppN terms[0]! (terms.extract 1 4))
  obtain ⟨f', hF, hG⟩ := hex
  let F := value P hg χ f
  let G := value P' hg' (χ⁻¹) f'
  refine ⟨f', ?_, ?_⟩
  · intro y
    have hfwd := congrFun hF (eᵥ y)
    have he : (twisted P' ν' f') (eᵥ y) = F ν y := by
      run_tac Lean.Elab.Tactic.withMainContext do
        (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getLocalDeclFromUserName `hfwd).toExpr
    have ht := scalarValue_twist_at hζ c hc ρ hJ s hs v B (P') ν' f' y
    have hn : weight ν' y ≠ 0 := Complex.exp_ne_zero _
    exact (congrArg (fun t : ℂ => (weight ν' y)⁻¹ * t) (he.symm.trans ht)).trans
      (inv_mul_cancel_left₀ hn _)
  · intro y
    have hrev := congrFun hG (eᵥ y)
    have he : G ν' y = massScale * (twisted P ν f) (eᵥ y) := by
      run_tac Lean.Elab.Tactic.withMainContext do
        (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getLocalDeclFromUserName `hrev).toExpr
    have ht := scalarValue_twist_at hζ c hc ρ hJ s hs v B P ν f y
    have hscale : massScale = scale := by
      dsimp only [massScale]
      rw [hmass, ENNReal.toReal_one, Complex.ofReal_one, one_pow, one_mul]
    exact he.trans ((congrArg (fun t : ℂ => massScale * t) ht).trans
      (congrArg (fun t : ℂ => t * (weight ν y * P.scalarValue hnᵥ f (eᵥ y))) hscale))

variable (f : letI := B.topology; (P.principalSeries hnᵥ).obj) (φ : E₀ → ℂ)

/-- For opposite selected lifts, the forward finite continuation and the continuation of its
untwisted value satisfy the selected integral comparisons and the inverse scale identity. -/
def KPFiniteSelectedContinuationPairStatement : Prop :=
  have := ‹μ.IsAddHaarMeasure›;
  projection Cᵥ (liftAt (a⁻¹)) = permutation (m + 1) Fᵥ w →
  P.centralCharacter = Zᵥ ω → (P').centralCharacter = Zᵥ ω' →
  IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ →
  IsKPRootPowerHeckeCharacter D₀ c ω' i.castSucc i.succ χ⁻¹ →
  (∀ t : Ideles K, ‖(χ.onIdeles t : ℂ)‖ =
    ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β) →
  μ (v.adicCompletionIntegers K) = 1 →
  (∀ y, φ y = P.scalarValue hnᵥ f (eᵥ y)) →
  ∃ F : V → E₀ → ℂ,
    IsKPSelectedLocalContinuation μ z β (den χ) F (fun x : L => x q) (kernel a φ) ∧
    ∀ ν : V, -1 < β + (z ν).re → β + (z ν).re < 1 →
      let ν' := kpWeylParameter w ν
      let φ' : E₀ → ℂ := fun y => (weight ν' y)⁻¹ * F ν y
      ∃ G : V → E₀ → ℂ,
        IsKPSelectedLocalContinuation μ z (-β) (den (χ⁻¹)) G (fun x : L => x q)
          (kernel (a⁻¹) φ') ∧
        ∀ y, G (kpWeylParameter w ν) y = scale * (weight ν y * φ y)

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency true in
theorem kpFiniteSelectedContinuationPair :
    KPFiniteSelectedContinuationPairStatement hζ c hc ρ hcoeff hJ s hs v B P i
      hv μ a hg ω ω' χ β f φ := by
  let := B.topology
  intro ha' hcenter hcenter' hχ hχ' hnorm hmass hφ
  let PBack := P.weylTwist («w» := w) (g := liftAt a) hg
  let backward := selectedValue hζ c hc ρ hcoeff hJ s hs v B i μ PBack
    (g := liftAt (a⁻¹)) ha' (χ⁻¹)
  have hnorm' := norm_onIdeles_inv hnorm
  let b : L := a⁻¹
  let χBack : HeckeCharacter K := χ⁻¹
  let βBack : ℝ := -β
  have hComparison := selectedValue_isContinuation hζ c hc ρ hcoeff hJ s hs v B (ε := ε) i hv μ
  have he := selectedLift_inverse hζ c hc ρ hJ s hs v a
  let F := selectedValue hζ c hc ρ hcoeff hJ s hs v B i μ P
    (g := liftAt a) hg χ f
  have hForward := selectedValue_isContinuation hζ c hc ρ hcoeff hJ s hs v B i hv μ P
    a hg ω χ β hcenter hχ hnorm f φ hφ
  refine ⟨F, ?_, ?_⟩
  · exact hForward
  intro ν hlow hhigh ν' φ'
  have hg' := projection_inverseLift hζ c hc ρ v i (g := liftAt a) hg
  have hInverse := selectedValue_inverseAt hζ c hc ρ hcoeff hJ s hs v B P i μ
    ω χ β (g := liftAt a) hg hg' hcenter hχ hnorm hmass
  run_tac Lean.Elab.Tactic.withMainContext do
    let terms ← #[`hInverse, `ν, `hlow, `hhigh, `f].mapM fun name =>
      return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note `hex
      (Lean.mkAppN terms[0]! (terms.extract 1 5))
    Lean.Elab.Tactic.replaceMainGoal [goal]
  obtain ⟨f', hφ', hG⟩ := hex
  let G : V → E₀ → ℂ := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let fn := (← Lean.Meta.getLocalDeclFromUserName `backward).toExpr
      let input := (← Lean.Meta.getLocalDeclFromUserName `f').toExpr
      (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp fn input)
  refine ⟨G, ?_, ?_⟩
  · run_tac Lean.Elab.Tactic.withMainContext do
      let terms ← #[`hComparison, `PBack, `b, `ha', `ω', `χBack, `βBack, `hcenter', `hχ',
        `hnorm', `f', `φ', `hφ'].mapM fun name =>
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkAppN terms[0]! (terms.extract 1 terms.size))
  intro y
  have h := selectedValue_congr hζ c hc ρ hcoeff hJ s hs v B i μ (P') ha' hg' he χ⁻¹ f'
  exact (congrFun (congrFun h ν') y).trans
    ((hG y).trans (congrArg (fun t => scale * (weight ν y * t)) (hφ y).symm))

end Langlands.KazhdanPatterson.WeilHilbertSymbol
