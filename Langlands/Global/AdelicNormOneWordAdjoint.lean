import Langlands.Global.AdelicNormOneWeightedLocalMass
import Langlands.Global.AdelicEisensteinCenterPairing
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicArchimedeanCharacterLog
import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # Adjoint identities for archimedean words on the norm-one quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Manifold ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  InfiniteAdelicGroupPoints Langlands.Geometry.Manifold ConstantTermDecay

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "ΓG" => rationalSubgroup F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "rep" => fun q : Q => (q.out : A₁).val
local notation "W" => smoothModel F d
local notation "IG" => 𝓘(ℝ, W)
local notation "IC" => 𝓘(ℝ, ℂ)

private def infiniteAbsoluteCharacter (χ : rationalCharacters G) (a : G∞) : ℂ :=
  (Real.exp (characterLog F G (ofInfinite F G a) χ) : ℝ)

private theorem infiniteAbsoluteCharacter_mul (χ : rationalCharacters G) (x y : G∞) :
    infiniteAbsoluteCharacter χ (x * y) = infiniteAbsoluteCharacter χ x * infiniteAbsoluteCharacter χ y := by
  rw [infiniteAbsoluteCharacter, map_mul, characterLog_mul]
  change ((Real.exp (characterLog F G (ofInfinite F G x) χ +
    characterLog F G (ofInfinite F G y) χ) : ℝ) : ℂ) = _
  rw [Real.exp_add, Complex.ofReal_mul]
  rfl

private theorem contMDiff_infiniteAbsoluteCharacter (χ : rationalCharacters G) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff IG IC ∞ (infiniteAbsoluteCharacter χ) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let logχ := archimedeanLogRegular F G (characterRegularFunction F G χ)
  have hL : ContMDiff IG 𝓘(ℝ, ℝ) ∞ logχ := by
    intro x
    apply contMDiffAt_archimedeanLogRegular F G hsmooth
    intro v
    rw [← characterUnits_val_eq_evaluation]
    exact Units.ne_zero (Units.map (Pi.evalMonoidHom _ v) (characterUnits F G χ.toMul _ x))
  have hE : ContMDiff IG IC ∞ (fun x => (Real.exp (logχ x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (Real.contDiff_exp.contMDiff.comp hL)
  exact hE.congr fun x => by
    rw [infiniteAbsoluteCharacter, characterLog_apply_ofInfinite]
    rfl

/-- Directions in which all archimedean absolute characters have zero derivative.
Their local right-orbit curves stay in the norm-one adelic subgroup. -/
def IsNormOneArchimedeanDirection (X : W) : Prop :=
  letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hsmooth
  ∀ χ : rationalCharacters G, mfderiv IG IC (infiniteAbsoluteCharacter χ) (1 : G∞) X = 0

/-- Every direction in the derived real Lie algebra is norm-one. -/
theorem isNormOneArchimedeanDirection_of_mem_derivedSeries :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
    ∀ X ∈ LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G∞) 1, IsNormOneArchimedeanDirection hsmooth X := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  intro X hX χ
  let L := (mfderiv IG IC (infiniteAbsoluteCharacter χ) (1 : G∞)).toLinearMap
  have hKer : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G∞) 1).toSubmodule ≤ L.ker := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, Z, rfl⟩
    exact mvfderiv_character_lie IG (infiniteAbsoluteCharacter_mul χ)
      (contMDiff_infiniteAbsoluteCharacter hsmooth χ) Y.val Z.val
  exact hKer hX

private theorem contMDiff_word_fixed_finite {f : A → ℂ} (hf : IsAdelicSmoothFunction F G f)
    (D : List W) (b : Gf) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff IG IC ∞ (fun a : G∞ => adelicIteratedDirectionalValue hsmooth D f (pair F G a b)) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  exact contMDiff_adelicIteratedDirectionalValue hsmooth f D
    (fun c => (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 c)) b

set_option maxHeartbeats 1000000 in
private theorem continuous_adelicWord {f : A → ℂ} (hf : IsAdelicSmoothFunction F G f) (D : List W) :
    Continuous (adelicIteratedDirectionalValue hsmooth D f) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  obtain ⟨L, hLo, hFixed⟩ := hf.2.2
  let T := Gf ⧸ L
  let p : Gf → T := QuotientGroup.mk
  let : DiscreteTopology T := QuotientGroup.discreteTopology hLo
  let Fword (b : Gf) (a : G∞) := adelicIteratedDirectionalValue hsmooth D f (pair F G a b)
  have hShift (b : Gf) : Fword (p b).out = Fword b := by
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (s := L) b
    funext y
    change adelicIteratedDirectionalValue hsmooth D f (pair F G y (p b).out) = _
    rw [show (p b).out = b * l.val from hl]
    simpa only [ofFinite_eq_pair, pair_mul, mul_one] using
      adelicIteratedDirectionalValue_mul_ofFinite hsmooth hFixed D l.val l.property (pair F G y b)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hLoc : ∀ᶠ y : A in 𝓝 x, p (finite F G y) = p (finite F G x) :=
    ((QuotientGroup.continuous_mk.comp (finite F G).continuous).tendsto x).eventually
      ((_root_.isOpen_discrete ({p (finite F G x)} : Set T)).mem_nhds (mem_singleton _))
  have hEq : adelicIteratedDirectionalValue hsmooth D f =ᶠ[𝓝 x]
      fun y => Fword (finite F G x) (infinite F G y) := by
    filter_upwards [hLoc] with y hy
    conv_lhs => rw [← pair_projections F G y]
    change Fword (finite F G y) (infinite F G y) = _
    rw [← hShift (finite F G y), hy, hShift]
  exact (((contMDiff_word_fixed_finite hsmooth hf D (finite F G x)).continuous.comp
    (infinite F G).continuous).continuousAt.congr hEq.symm)

private theorem leftInvariant_adelicWord {f : A → ℂ} (hf : IsLeftInvariantUnder F G ΓG f) (D : List W) :
    IsLeftInvariantUnder F G ΓG (adelicIteratedDirectionalValue hsmooth D f) := by
  intro r hr a
  rw [← adelicIteratedDirectionalValue_leftMul, show (fun y => f (r * y)) = f from funext (hf r hr)]

set_option maxHeartbeats 1200000 in
/-- A norm-one direction has a local integral curve acting from the right on adelic
functions. Its values on one closed interval lie in a compact subset of the adeles. -/
theorem exists_normOneDirectionalCurve (X : W) (hX : IsNormOneArchimedeanDirection hsmooth X) :
    ∃ (curve : ℝ → A₁) (ε : ℝ) (S : Set A),
      0 < ε ∧ curve 0 = 1 ∧ IsCompact S ∧ (∀ t ∈ Metric.closedBall (0 : ℝ) ε, (curve t).val ∈ S) ∧
      ∀ (f : A → ℂ), IsAdelicSmoothFunction F G f → ∀ (D : List W) (x : A),
        ∀ t ∈ Metric.ball (0 : ℝ) ε,
        HasDerivAt (fun r => adelicIteratedDirectionalValue hsmooth D f (x * (curve r).val))
          (adelicIteratedDirectionalValue hsmooth (X :: D) f (x * (curve t).val)) t := by
  classical
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  obtain ⟨curve, r, hr, h0, hC, hD⟩ := exists_groupDirectionalCurve (G := G∞) X
  let U := Metric.ball (0 : ℝ) r
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : 0 ∈ U := Metric.mem_ball_self hr
  have hNorm (t : ℝ) (ht : t ∈ U) : ofInfinite F G (curve t) ∈ A₁ := by
    apply (characterLog_eq_zero_iff F G _).mp
    refine AddMonoidHom.ext fun χ => ?_
    have hK : mvfderiv IG (infiniteAbsoluteCharacter χ) 1 X = 0 := hX χ
    let f := infiniteAbsoluteCharacter χ
    have hs := contMDiff_infiniteAbsoluteCharacter hsmooth χ
    have hdz (s : ℝ) (hsU : s ∈ U) : HasDerivAt (fun u => f (curve u)) 0 s := by
      have h : HasDerivAt (fun u => f (curve u))
          (groupDirectionalValue IG X (infiniteAbsoluteCharacter χ) (curve s)) s := by
        simpa only [one_mul] using hD (infiniteAbsoluteCharacter χ) hs 1 s hsU
      have hval : groupDirectionalValue IG X (infiniteAbsoluteCharacter χ) (curve s) = 0 :=
        (groupDirectionalValue_character IG (infiniteAbsoluteCharacter_mul χ) hs X (curve s)).trans
          (by rw [hK, mul_zero])
      exact h.congr_deriv hval
    have he := hU.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (fun s hs => (hdz s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hdz s hs).deriv) ht h0U
    have hAtZero : f (curve 0) = (Real.exp 0 : ℝ) := by
      rw [h0, show f 1 = (Real.exp (characterLog F G (ofInfinite F G 1) χ) : ℝ) from rfl,
        map_one, characterLog_one]
      rfl
    rw [hAtZero] at he
    exact Real.exp_injective (Complex.ofReal_injective he)
  let c (t : ℝ) : A₁ := if ht : t ∈ U then ⟨ofInfinite F G (curve t), hNorm t ht⟩ else 1
  have hct (t : ℝ) (ht : t ∈ U) : (c t).val = ofInfinite F G (curve t) := by simp [c, ht]
  let ε := r / 2
  let S := (fun t => ofInfinite F G (curve t)) '' Metric.closedBall (0 : ℝ) ε
  have hε : 0 < ε := half_pos hr
  have hClosed : Metric.closedBall (0 : ℝ) ε ⊆ U := Metric.closedBall_subset_ball (half_lt_self hr)
  refine ⟨c, ε, S, hε, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hct 0 h0U, h0, map_one]
    rfl
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      ((ofInfinite F G).continuous.comp_continuousOn (hC.mono (Metric.closedBall_subset_closedBall (half_le_self hr.le))))
  · intro t ht
    exact ⟨t, ht, (hct t (hClosed ht)).symm⟩
  · intro f hf D x t ht
    have htU := hClosed (Metric.ball_subset_closedBall ht)
    let b := finite F G x
    let a := infinite F G x
    let fD (y : G∞) := adelicIteratedDirectionalValue hsmooth D f (pair F G y b)
    have hfD : ContMDiff IG IC ∞ fD := contMDiff_word_fixed_finite hsmooth hf D b
    have hDer := hD fD hfD a t htU
    have hEval (y : G∞) : pair F G (a * y) b = x * ofInfinite F G y := by
      conv_rhs => rw [← pair_projections F G x, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
    have hEq : (fun s => fD (a * curve s)) =ᶠ[𝓝 t]
        (fun s => adelicIteratedDirectionalValue hsmooth D f (x * (c s).val)) := by
      filter_upwards [hU.mem_nhds htU] with s hs
      change adelicIteratedDirectionalValue hsmooth D f (pair F G (a * curve s) b) = _
      rw [hEval, hct s hs]
    apply hDer.congr_of_eventuallyEq hEq.symm |>.congr_deriv
    rw [adelicIteratedDirectionalValue_cons, hct t htU, ← hEval, adelicDirectionalValue_pair]

private theorem wordRestriction_rightTranslate {f : A → ℂ}
    (hf : IsLeftInvariantUnder F G ΓG f) (D : List W) (a : A₁) (q : Q) :
    normOneRationalRestriction (adelicIteratedDirectionalValue hsmooth D f)
        (LeftCosetSpace.rightTranslate Γ a q) = adelicIteratedDirectionalValue hsmooth D f (rep q * a.val) := by
  let H := normOneRationalRestriction (adelicIteratedDirectionalValue hsmooth D f)
  calc H (LeftCosetSpace.rightTranslate Γ a q) = H (LeftCosetSpace.rightTranslate Γ a (LeftCosetSpace.mk Γ q.out)) :=
        congrArg (fun x => H (LeftCosetSpace.rightTranslate Γ a x)) (Quotient.out_eq q).symm
    _ = _ := normOneRationalRestriction_mk (leftInvariant_adelicWord hsmooth hf D) (q.out * a)

section WeightedAdjoint

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (K : Subgroup (AdelicGroupPoints F G))

local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)
local notation "form" => IsAutomorphicFunctionOn F G hsmooth hcalc ΓG (K.comap (ofInfinite F G).toMonoidHom) rho

/-- A tempered automorphic form and a split-centre unitary test with every logarithmic `L²`
moment may be paired after any right derivatives. A word in norm-one directions transfers
across the pairing with reversal and the sign of its length. -/
def NormOneWordAdjointStatement : Prop :=
  IsConnectedReductive G → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ f g : A → ℂ, form f → form g → HasUniformSiegelTemperedBound rho (fun _ : Unit => f) →
    (∀ z : RestrictionSplitCentre.canonicalSubgroup F G, ∀ x : A, ‖g (z.val * x)‖ = ‖g x‖) →
    (∀ m : ℕ, MemLp (fun q => normOneRationalRestriction g q * ((τ q : ℝ) : ℂ) ^ m) 2 dG) →
    let P (U V : List W) (q : Q) :=
      adelicIteratedDirectionalValue hsmooth U f (rep q) *
        starRingEnd ℂ (adelicIteratedDirectionalValue hsmooth V g (rep q))
    (∀ U V, Integrable (P U V) dG) ∧
    ∀ (D U V : List W), (∀ X ∈ D, IsNormOneArchimedeanDirection hsmooth X) →
      (∫ q, P (D ++ U) V q ∂dG) = (-1 : ℂ) ^ D.length * (∫ q, P U (D.reverse ++ V) q ∂dG)

set_option maxHeartbeats 2500000 in
theorem normOneWordAdjoint : NormOneWordAdjointStatement hsmooth rho hcalc K := by
  intro hG hK hρ f g hf hg hTemp hCov hMoments P
  have hCompact (U V : List W) (S : Set A) (hS : IsCompact S) :
      ∃ b : Q → ℝ, Integrable b dG ∧
        ∀ᵐ q : Q ∂dG, ∀ w ∈ S,
          ‖adelicIteratedDirectionalValue hsmooth U f (rep q * w)‖ *
            ‖adelicIteratedDirectionalValue hsmooth V g (rep q * w)‖ ≤ b q := by
    obtain ⟨m, a, ha, hFa⟩ := normOneTemperedDerivativeMajorant rho hsmooth hcalc K hG hK f hf hρ hTemp U hS
    obtain ⟨b, hb, hGb⟩ := normOneWeightedDerivativeMajorant rho hsmooth hcalc K hG hK
      g hg hCov m (hMoments m) V S hS
    refine ⟨fun q => ‖a q‖ * ‖b q‖, ha.norm.integrable_mul hb.norm, ?_⟩
    filter_upwards [hFa, hGb] with q hF hB w hw
    let v := adelicIteratedDirectionalValue hsmooth V g (rep q * w)
    have hτ := (zero_le_one.trans (one_le_rationalLogHeight rho (normOneQuotientInclusion F G q)))
    calc ‖adelicIteratedDirectionalValue hsmooth U f (rep q * w)‖ * ‖v‖ ≤ (a q * τ q ^ m) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hF w hw) (norm_nonneg _)
      _ ≤ (‖a q‖ * τ q ^ m) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ _)) (norm_nonneg _)
      _ = ‖a q‖ * (‖v‖ * τ q ^ m) := by ring
      _ ≤ ‖a q‖ * ‖b q‖ := mul_le_mul_of_nonneg_left ((hB w hw).trans (le_abs_self _)) (norm_nonneg _)
  let fQ (U : List W) := normOneRationalRestriction (adelicIteratedDirectionalValue hsmooth U f)
  let gQ (V : List W) := normOneRationalRestriction (adelicIteratedDirectionalValue hsmooth V g)
  let hre : ∀ U V q, P U V q = fQ U q * starRingEnd ℂ (gQ V q) := fun _ _ _ => rfl
  have hfQ (U : List W) : Continuous (fQ U) :=
    continuous_normOneRationalRestriction (continuous_adelicWord hsmooth hf.2.1 U)
      (leftInvariant_adelicWord hsmooth hf.1 U)
  have hgQ (V : List W) : Continuous (gQ V) :=
    continuous_normOneRationalRestriction (continuous_adelicWord hsmooth hg.2.1 V)
      (leftInvariant_adelicWord hsmooth hg.1 V)
  have hI (U V : List W) : Integrable (P U V) dG := by
    obtain ⟨b, hb, h⟩ := hCompact U V ({1} : Set A) isCompact_singleton
    have hc : Continuous (P U V) :=
      ((hfQ U).mul (Complex.continuous_conj.comp (hgQ V))).congr (fun q => (hre U V q).symm)
    refine hb.mono' hc.aestronglyMeasurable ?_
    filter_upwards [h] with q hq
    rw [hre, norm_mul, Complex.norm_conj]
    change ‖adelicIteratedDirectionalValue hsmooth U f (rep q)‖ *
      ‖adelicIteratedDirectionalValue hsmooth V g (rep q)‖ ≤ b q
    simpa only [mul_one] using hq 1 (mem_singleton 1)
  have hStep (X : W) (hX : IsNormOneArchimedeanDirection hsmooth X) (U V : List W) :
      (∫ q, P (X :: U) V q ∂dG) = -(∫ q, P U (X :: V) q ∂dG) := by
    obtain ⟨curve, ε, S, hε, hcurve, hS, hsc, hDer⟩ := exists_normOneDirectionalCurve hsmooth X hX
    obtain ⟨a, ha, hA⟩ := hCompact (X :: U) V S hS
    obtain ⟨b, hb, hB⟩ := hCompact U (X :: V) S hS
    simp only [hre]
    refine integral_normOne_directional_adjoint hG (fQ U) (gQ V) (fQ (X :: U)) (gQ (X :: V))
      curve hcurve (hI U V) (hI (X :: U) V) (hI U (X :: V))
      (Metric.ball_mem_nhds (0 : ℝ) hε) (fun q => a q + b q) (ha.add hb) ?_ ?_
    · filter_upwards [hA, hB] with q hqA hqB
      intro t ht
      have hmem := hsc t (Metric.ball_subset_closedBall ht)
      have hF (D : List W) : fQ D (LeftCosetSpace.rightTranslate Γ (curve t) q) =
          adelicIteratedDirectionalValue hsmooth D f (rep q * (curve t).val) :=
        wordRestriction_rightTranslate hsmooth hf.1 D (curve t) q
      have hG' (D : List W) : gQ D (LeftCosetSpace.rightTranslate Γ (curve t) q) =
          adelicIteratedDirectionalValue hsmooth D g (rep q * (curve t).val) :=
        wordRestriction_rightTranslate hsmooth hg.1 D (curve t) q
      simp only [hF, hG']
      exact (norm_add_le _ _).trans (add_le_add
        (by simpa only [norm_mul, Complex.norm_conj] using hqA (curve t).val hmem)
        (by simpa only [norm_mul, Complex.norm_conj] using hqB (curve t).val hmem))
    · refine Eventually.of_forall fun q t ht => ⟨?_, ?_⟩
      · simpa only [fQ, wordRestriction_rightTranslate hsmooth hf.1] using hDer f hf.2.1 U (rep q) t ht
      · simpa only [gQ, wordRestriction_rightTranslate hsmooth hg.1] using hDer g hg.2.1 V (rep q) t ht
  refine ⟨hI, fun D => ?_⟩
  induction D with
  | nil => simp
  | cons X D ih =>
    intro U V hDirs
    have hX := hDirs X (List.mem_cons_self)
    have hD : ∀ Y ∈ D, IsNormOneArchimedeanDirection hsmooth Y :=
      fun Y hY => hDirs Y (List.mem_cons_of_mem X hY)
    rw [List.cons_append, hStep X hX, ih U (X :: V) hD, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons, pow_succ]
    ring

end WeightedAdjoint

end Langlands.Global
