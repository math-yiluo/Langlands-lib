import Langlands.Global.AdelicNormOneWordAdjoint

/-! # Ambient differential words in a fixed split-central character -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Manifold ContDiff Topology Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  InfiniteAdelicGroupPoints Langlands.Geometry.Manifold ConstantTermDecay PositiveRealTorus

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
local notation "Z₀" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Dword" => adelicIteratedDirectionalValue hsmooth

private theorem word_splitCentralCovariance {f : A → ℂ} (hf : IsAdelicSmoothFunction F G f)
    {z : A} {c : ℂ} (h : ∀ x, f (z * x) = c * f x) (D : List W) (x : A) :
    Dword D f (z * x) = c * Dword D f x := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  rw [← adelicIteratedDirectionalValue_leftMul, funext h]
  have hLin := adelicIteratedDirectionalValue_sum hsmooth (Finset.univ : Finset Unit)
    (fun _ => c) (fun _ => f) D
    (fun _ b => (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 b))
  simpa only [Finset.univ_unique, Finset.sum_singleton] using congrFun hLin x

set_option maxHeartbeats 1100000 in
/-- A compact part of an ambient directional curve, with the actual derivative rule
for smooth adelic functions and their smooth archimedean derivative words. -/
theorem exists_ambientDirectionalCurve (X : W) :
    ∃ (c : ℝ → A) (ε : ℝ) (S : Set A), 0 < ε ∧ c 0 = 1 ∧ IsCompact S ∧
      (∀ t ∈ Metric.closedBall (0 : ℝ) ε, c t ∈ S) ∧
      ∀ (f : A → ℂ), IsAdelicSmoothFunction F G f → ∀ (D : List W) (x : A),
        ∀ t ∈ Metric.ball (0 : ℝ) ε,
        HasDerivAt (fun s => Dword D f (x * c s)) (Dword (X :: D) f (x * c t)) t := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  obtain ⟨curve, ε, hε, hc0, hc, hDer⟩ := exists_groupDirectionalCurve (G := G∞) X
  let c := fun t => ofInfinite F G (curve t)
  let S := c '' Metric.closedBall (0 : ℝ) ε
  refine ⟨c, ε, S, hε, by simp only [c, hc0, map_one],
    (isCompact_closedBall _ _).image_of_continuousOn ((ofInfinite F G).continuous.comp_continuousOn hc),
    fun t ht => mem_image_of_mem c ht, fun f hf D x t ht => ?_⟩
  let b := finite F G x
  let a := infinite F G x
  let fD (y : G∞) := Dword D f (pair F G y b)
  have hD : ContMDiff IG IC ∞ fD := contMDiff_adelicIteratedDirectionalValue hsmooth f D
    (fun b' => (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 b')) b
  have hMul (y : G∞) : pair F G (a * y) b = x * ofInfinite F G y := by
    conv_rhs => rw [← pair_projections F G x, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  have hDer' := hDer fD hD a t ht
  have hEq : (fun s => fD (a * curve s)) = fun s => Dword D f (x * c s) :=
    funext fun s => congrArg (Dword D f) (hMul (curve s))
  rw [hEq] at hDer'
  refine hDer'.congr_deriv ?_
  rw [adelicIteratedDirectionalValue_cons, show c t = ofInfinite F G (curve t) from rfl,
    ← hMul, adelicDirectionalValue_pair]

omit [IsAffine G.X.left] in
private theorem normOneRationalRestriction_rightTranslate_of_leftInvariant {f : A → ℂ}
    (hf : IsLeftInvariantUnder F G ΓG f) (a : A₁) (q : Q) :
    normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ a q) = f (rep q * a.val) := by
  calc
    _ = normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ a (LeftCosetSpace.mk Γ q.out)) :=
      congrArg (normOneRationalRestriction f ∘ LeftCosetSpace.rightTranslate Γ a) (Quotient.out_eq q).symm
    _ = f (rep q * a.val) := normOneRationalRestriction_mk hf (q.out * a)

variable [LocallyOfFiniteType G.X.hom]

/-- Under the actual central product decomposition, a split-central invariant function
has the same right translations on the norm-one quotient as under the projected points. -/
theorem exists_normOneProjection_rightTranslate (hG : IsConnectedReductive G) :
    ∃ pr : A →ₜ* A₁, ∀ f : A → ℂ, IsLeftInvariantUnder F G ΓG f →
      IsLeftInvariantUnder F G Z₀ f → ∀ (s : A) (q : Q),
        normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ (pr s) q) = f (rep q * s) := by
  let T := RestrictionSplitCentre.canonicalTorus F G
  let j := RestrictionSplitCentre.canonicalComponent F G
  have hSplit := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  have hT : IsSplitTorus T.toGrp := hSplit.1.1.1
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite _
  let := RestrictionSplitCentre.canonical_finiteIndex F G hG
  let hi := RestrictionSplitCentre.canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let pr := normOneProjection F G T j hi I e hSplit.1.2
  refine ⟨pr, fun f hRat hCentre s q => ?_⟩
  rw [normOneRationalRestriction_rightTranslate_of_leftInvariant hRat]
  let z := positiveFactor F G T j hi I e s
  have hz : positivePointMap F G T j z ∈ Z₀ := by
    rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup]
    exact ⟨z.val, z.property, rfl⟩
  conv_rhs => rw [← positivePointMap_mul_normOneFactor F G T j hi I e s]
  rw [← mul_assoc, (positivePointMap_commute F G T j hSplit.1.2 z (rep q)).eq.symm, mul_assoc, hCentre _ hz]
  rfl

variable [IsAffineHom G.X.hom] {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (K : Subgroup (AdelicGroupPoints F G))

local notation "form" => IsAutomorphicFunctionOn F G hsmooth hcalc ΓG (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)

/-- Pairings in one unitary split-central character admit the signed reverse word adjoint
for arbitrary ambient archimedean derivatives on the norm-one quotient. -/
def NormOneAmbientWordAdjointStatement : Prop :=
  IsConnectedReductive G → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ f g : A → ℂ, form f → form g → HasUniformSiegelTemperedBound rho (fun _ : Unit => f) →
    ∀ ξ : Z₀ → ℂ, (∀ z, ‖ξ z‖ = 1) →
    (∀ z : Z₀, ∀ x : A, f (z.val * x) = ξ z * f x) →
    (∀ z : Z₀, ∀ x : A, g (z.val * x) = ξ z * g x) →
    (∀ m : ℕ, MemLp (fun q => normOneRationalRestriction g q * ((τ q : ℝ) : ℂ) ^ m) 2 dG) →
    let P (U V : List W) (q : Q) := Dword U f (rep q) * starRingEnd ℂ (Dword V g (rep q))
    (∀ U V, Integrable (P U V) dG) ∧
    ∀ D U V : List W,
      (∫ q, P (D ++ U) V q ∂dG) = (-1 : ℂ) ^ D.length * (∫ q, P U (D.reverse ++ V) q ∂dG)

set_option maxHeartbeats 2800000 in
theorem normOneAmbientWordAdjoint : NormOneAmbientWordAdjointStatement hsmooth rho hcalc K := by
  intro hG hK hρ f g hf hg hTemp ξ hξ hFC hGC hMoments P
  have hCov (z : Z₀) (x : A) : ‖g (z.val * x)‖ = ‖g x‖ := by rw [hGC, norm_mul, hξ, one_mul]
  have hI := (normOneWordAdjoint hsmooth rho hcalc K hG hK hρ f g hf hg hTemp hCov hMoments).1
  obtain ⟨pr, hPr⟩ := exists_normOneProjection_rightTranslate hG
  let J (U V : List W) (x : A) := Dword U f x * starRingEnd ℂ (Dword V g x)
  have hJΓ (U V : List W) : IsLeftInvariantUnder F G ΓG (J U V) := by
    intro r hr x
    simp only [J, ← adelicIteratedDirectionalValue_leftMul, funext (hf.1 r hr), funext (hg.1 r hr)]
  have hJZ (U V : List W) : IsLeftInvariantUnder F G Z₀ (J U V) := by
    intro z hz x
    let a : Z₀ := ⟨z, hz⟩
    have hUnit : ξ a * starRingEnd ℂ (ξ a) = 1 := by
      rw [starRingEnd_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ,
        one_pow, Complex.ofReal_one]
    change Dword U f (a.val * x) * starRingEnd ℂ (Dword V g (a.val * x)) = J U V x
    rw [word_splitCentralCovariance hsmooth hf.2.1 (hFC a) U x,
      word_splitCentralCovariance hsmooth hg.2.1 (hGC a) V x, map_mul]
    rw [show (ξ a * Dword U f x) * (starRingEnd ℂ (ξ a) * starRingEnd ℂ (Dword V g x)) =
      (ξ a * starRingEnd ℂ (ξ a)) * J U V x by unfold J; ring, hUnit, one_mul]
  have hCompact (U V : List W) (S : Set A) (hS : IsCompact S) :
      ∃ b : Q → ℝ, Integrable b dG ∧
        ∀ᵐ q : Q ∂dG, ∀ w ∈ S, ‖J U V (rep q * w)‖ ≤ b q := by
    obtain ⟨m, a, ha, hA⟩ := normOneTemperedDerivativeMajorant rho hsmooth hcalc K hG hK f hf hρ hTemp U hS
    obtain ⟨b, hb, hB⟩ := normOneWeightedDerivativeMajorant rho hsmooth hcalc K hG hK
      g hg hCov m (hMoments m) V S hS
    refine ⟨fun q => ‖a q‖ * ‖b q‖, ha.norm.integrable_mul hb.norm, ?_⟩
    filter_upwards [hA, hB] with q hAq hBq w hw
    have hτ := zero_le_one.trans (one_le_rationalLogHeight rho (normOneQuotientInclusion F G q))
    have hF := (hAq w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ _))
    have hG' := (hBq w hw).trans (le_abs_self _)
    rw [show ‖J U V (rep q * w)‖ = ‖Dword U f (rep q * w)‖ * ‖Dword V g (rep q * w)‖ by
      change ‖Dword U f (rep q * w) * starRingEnd ℂ (Dword V g (rep q * w))‖ = _
      rw [norm_mul, Complex.norm_conj]]
    calc
      _ ≤ (‖a q‖ * τ q ^ m) * ‖Dword V g (rep q * w)‖ :=
        mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      _ = ‖a q‖ * (‖Dword V g (rep q * w)‖ * τ q ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG' (norm_nonneg _)
  have hStep (X : W) (U V : List W) :
      (∫ q, P (X :: U) V q ∂dG) = -(∫ q, P U (X :: V) q ∂dG) := by
    obtain ⟨c, ε, S, hε, hc0, hS, hc, hDer⟩ := exists_ambientDirectionalCurve hsmooth X
    obtain ⟨a, ha, hA⟩ := hCompact (X :: U) V S hS
    obtain ⟨b, hb, hB⟩ := hCompact U (X :: V) S hS
    let dJ (t : ℝ) (q : Q) := J (X :: U) V (rep q * c t) + J U (X :: V) (rep q * c t)
    have hJ0 : dJ 0 = fun q => P (X :: U) V q + P U (X :: V) q := by
      funext q
      simp only [dJ, hc0, mul_one]
      rfl
    have hMeas : AEStronglyMeasurable (dJ 0) dG := by
      rw [hJ0]
      exact (hI (X :: U) V).aestronglyMeasurable.add (hI U (X :: V)).aestronglyMeasurable
    have h0 : pr (c 0) = 1 := by rw [hc0, map_one]
    have hz := (integral_rightTranslate_derivative_eq_zero hG (normOneRationalRestriction (J U V))
      (hI U V) (fun t => pr (c t)) h0 dJ hMeas (Metric.ball_mem_nhds (0 : ℝ) hε)
      (fun q => a q + b q) (ha.add hb) ?_ ?_).2
    · rw [hJ0, integral_add (hI (X :: U) V) (hI U (X :: V))] at hz
      exact eq_neg_of_add_eq_zero_left hz
    · filter_upwards [hA, hB] with q hAq hBq t ht
      have hw := hc t (Metric.ball_subset_closedBall ht)
      exact (norm_add_le _ _).trans (add_le_add (hAq (c t) hw) (hBq (c t) hw))
    · refine Eventually.of_forall fun q t ht => ?_
      simp only [hPr (J U V) (hJΓ U V) (hJZ U V)]
      have hF := hDer f hf.2.1 U (rep q) t ht
      have hG' := hDer g hg.2.1 V (rep q) t ht
      have hConj : HasDerivAt (fun s => starRingEnd ℂ (Dword V g (rep q * c s)))
          (starRingEnd ℂ (Dword (X :: V) g (rep q * c t))) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hG'
      simpa only [J, dJ, Pi.mul_def, add_comm] using hF.mul hConj
  refine ⟨hI, fun D => ?_⟩
  induction D with
  | nil => simp
  | cons X D ih =>
    intro U V
    rw [List.cons_append, hStep, ih U (X :: V), List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, pow_succ]
    ring

end Langlands.Global
