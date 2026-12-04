import Langlands.Global.AdelicNormOneTruncationPairingDerivative
import Langlands.Global.AdelicCompactRightTranslateGrowth
import Langlands.Global.AdelicNormOneUniformGrowthFamily
import Langlands.Global.AdelicNormOneDifferentialRestriction
import Langlands.Global.AdelicNormOneEnvelopingAdjoint

/-! # Right-orbit derivatives of a norm-one single-truncation pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Topology
open scoped CategoryTheory.MonObj Classical ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces Automorphic.GroupSchemeFunctions RepresentationGrowth
  Langlands.Geometry.Manifold

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "I" => 𝓘(ℝ, W)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "ev" => finitePlotSmoothEvaluation F G
local notation "right[" k "]" => finitePlotSmoothRightAction F G (ofInfinite F G k)
local notation "H" => adelicSourceNorm F G rho
local notation "Ht" => adelicHeight F G rho

set_option maxHeartbeats 3300000 in
private theorem exists_translatedEnveloping_sourceNormBound
    (hN : 0 < N) (f : S) (p : ℕ)
    (hf : ∀ a : U, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A, ‖ev (act a f) x‖ ≤ C * Ht x ^ p)
    (a : U) {C : Set G∞} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ C, ∀ x : A, ‖ev (act a (right[k] f)) x‖ ≤ B * H x ^ (p : ℝ) := by
  let slices := finitePlotSmoothSlice F G
  have hg (b : FiniteAdelicGroupPoints F G) (a : U) (x : G∞) :
      (plotSmoothEnvelopingAction F G hsmooth hcalc a (slices b f)).val x =
        ev (act a f) (pair F G x b) := by
    rw [← finitePlotSmoothSlice_envelopingAction, finitePlotSmoothSlice_apply]
    rfl
  have hgrowth (a : U) : ∃ B : ℝ, 0 ≤ B ∧ ∀ b x,
      ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (slices b f)).val x‖ ≤
        B * Ht (pair F G x b) ^ (p : ℝ) := by
    obtain ⟨B, hB, h⟩ := hf a
    exact ⟨B, hB, fun b x => by simpa only [hg, Real.rpow_natCast] using h (pair F G x b)⟩
  obtain ⟨B, hB, hbound⟩ := exists_uniformGrowth_plotSmoothRightTranslation hsmooth hcalc
    rho hN (fun b => slices b f) (p : ℝ) (Nat.cast_nonneg p) hgrowth a hC
  let scale : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hscale : 0 < scale := pow_pos (Nat.cast_pos.mpr hN) _
  refine ⟨B * scale ^ (p : ℝ), mul_nonneg hB (Real.rpow_nonneg hscale.le _), fun k hk x => ?_⟩
  have hslice (b : FiniteAdelicGroupPoints F G) :
      slices b (right[k] f) = plotSmoothRightTranslation k (slices b f) := by
    apply Subtype.ext
    funext y
    exact finitePlotSmoothSlice_infiniteRightAction_apply F G b k y f
  have he (b : FiniteAdelicGroupPoints F G) (x : G∞) :
      ev (act a (right[k] f)) (pair F G x b) =
        (plotSmoothEnvelopingAction F G hsmooth hcalc a
          (plotSmoothRightTranslation k (slices b f))).val x := by
    rw [← hslice b, ← finitePlotSmoothSlice_envelopingAction, finitePlotSmoothSlice_apply]
    rfl
  have h := hbound k hk (finite F G x) (infinite F G x)
  rw [← he, pair_projections, adelicHeight_eq_scalar_mul_sourceNorm,
    Real.mul_rpow hscale.le (adelicSourceNorm_pos F G rho hN x).le] at h
  simpa only [mul_assoc, scale] using h

private theorem finitePlotSmoothRightAction_infinite_preserves_level
    {L : Subgroup (FiniteAdelicGroupPoints F G)} (k : G∞) (f : S)
    (hf : f.val ∈ levelSubmodule F G L) :
    (right[k] f).val ∈ levelSubmodule F G L := by
  intro l
  let R := continuousRightAction F G
  let b := ofFinite F G l.val
  let a := ofInfinite F G k
  change R b (R a f.val) = R a f.val
  rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F G k l.val).eq,
    map_mul, Module.End.mul_apply]
  exact congrArg (R a) (hf l)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {e : ℕ} (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Q" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "kernel" => normOneSingleTruncationKernel hG hi D hK hρ
local notation "word" => adelicDirectionalWordEnveloping hsmooth
local notation "growth" => HasAdelicUniformPolynomialGrowth F G rho hsmooth hcalc

set_option maxHeartbeats 5600000 in
include hν atlas in
/-- A simultaneous right orbit of two uniformly moderate smooth functions
is differentiable in the fixed single-truncation pairing. The two
derivatives at the identity are the actual archimedean generators. -/
theorem exists_hasDerivAt_normOneSingleTruncationPairing_rightOrbit
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ (X : W), ∃ curve : ℝ → G∞, curve 0 = 1 ∧
      ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
      ∀ f g : S, growth f → growth g →
      let a := word [X]
      Integrable (kernel Tp (ev f) (ev g)) μ ∧
      Integrable (kernel Tp (ev (act a f)) (ev g)) μ ∧
      Integrable (kernel Tp (ev f) (ev (act a g))) μ ∧
      HasDerivAt
        (fun t => ∫ q, kernel Tp (ev (right[curve t] f)) (ev (right[curve t] g)) q ∂μ)
        ((∫ q, kernel Tp (ev (act a f)) (ev g) q ∂μ) +
          (∫ q, kernel Tp (ev f) (ev (act a g)) q ∂μ)) 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  obtain ⟨c, hder⟩ := exists_hasDerivAt_normOneSingleTruncationPairing atlas hG hi hν D hK hρ rho hN hClosed
  refine ⟨c, fun X => ?_⟩
  obtain ⟨curve, ε, hε, h0, hc, hcurve⟩ := exists_groupDirectionalCurve (G := G∞) X
  refine ⟨curve, h0, ?_⟩
  intro Tp hTp f g hf hg a
  let C := curve '' Metric.closedBall (0 : ℝ) ε
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn hc
  let rt (v : S) (t : ℝ) := right[curve t] v
  have hex (v : S) (t : ℝ) (x : A) : ev (rt v t) x = ev v (x * ofInfinite F G (curve t)) := rfl
  have hinv (v : S) : IsLeftInvariantUnder F G Γ (ev v) := by
    rintro _ ⟨rQ, rfl⟩ x
    exact evaluate_rational_mul F G v.val rQ x
  have hcont (v : S) : Continuous (ev v) := v.val.property
  have hjoint (v : S) :
      ContinuousOn (fun z : ℝ × A => ev (rt v z.1) z.2)
        (Metric.closedBall (0 : ℝ) ε ×ˢ Set.univ) := by
    simp only [hex]
    exact (hcont v).comp_continuousOn
      (continuous_snd.continuousOn.mul ((ofInfinite F G).continuous.comp_continuousOn
        (hc.comp continuous_fst.continuousOn fun _ hz => hz.1)))
  have hderPoint (v : S) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) (x : A) :
      HasDerivAt (fun s => ev (rt v s) x) (ev (rt (act a v) t) x) t := by
    let b := finite F G x
    let y := infinite F G x
    let u := finitePlotSmoothSlice F G b v
    have h := hcurve u.val ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp u.property) y t ht
    simp only [hex]
    have hm (s : ℝ) : x * ofInfinite F G (curve s) = pair F G (y * curve s) b := by
      conv_lhs => rw [← pair_projections F G x]
      rw [ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
    simp only [hm]
    rw [show ev (act a v) = adelicIteratedDirectionalValue hsmooth [X] (ev v) from
      evaluate_adelicDirectionalWordEnveloping hsmooth hcalc [X] v,
      adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil, adelicDirectionalValue_pair]
    have hu : u.val = fun z => ev v (pair F G z b) :=
      funext fun z => finitePlotSmoothSlice_apply F G b v z
    rw [hu] at h
    exact h
  obtain ⟨L, hLo, hLc, hLf⟩ := finiteSmooth_hasFiniteLevel F G
    (FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F G).choose
    (FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F G).choose_spec f.val f.property.2
  have hLdf : (act a f).val ∈ levelSubmodule F G L :=
    finitePlotSmoothEnvelopingAction_preserves_level F G hsmooth hcalc a L f hLf
  have hcr (v : S) (hv : v.val ∈ levelSubmodule F G L) (t : ℝ) :
      IsNormOneCr atlas ∞ L hLc (fun x : A₁ => ev (rt v t) x.val) :=
    isNormOneCr_evaluate_of_level atlas (rt v t) hLc
      (finitePlotSmoothRightAction_infinite_preserves_level (curve t) v hv)
  obtain ⟨p, hp⟩ := hf
  obtain ⟨n, hn⟩ := hg
  have hb (v : S) (r : ℕ)
      (hv : ∀ b : U, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : A, ‖ev (act b v) x‖ ≤ B * Ht x ^ r)
      (b : U) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ x : A,
        ‖ev (act b (rt v t)) x‖ ≤ M * H x ^ (r : ℝ) := by
    obtain ⟨M, hM, hB⟩ := exists_translatedEnveloping_sourceNormBound hsmooth hcalc rho hN v r hv b hC
    exact ⟨M, hM, fun t ht => hB (curve t) ⟨t, Metric.ball_subset_closedBall ht, rfl⟩⟩
  have hbd (v : S) (r : ℕ)
      (hv : ∀ b : U, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : A, ‖ev (act b v) x‖ ≤ B * Ht x ^ r) :
      ∀ b : U, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : A, ‖ev (act b (act a v)) x‖ ≤ M * Ht x ^ r := by
    intro b
    simpa only [map_mul, Module.End.mul_apply] using hv (b * a)
  have hFirst (E : NormOneDifferentialWord e) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ x : A₁,
      ‖normOneDifferential atlas E (fun y => ev (rt f t) y.val) x‖ ≤ B * H x.val ^ (p : ℝ) ∧
      ‖normOneDifferential atlas E (fun y => ev (rt (act a f) t) y.val) x‖ ≤ B * H x.val ^ (p : ℝ) := by
    obtain ⟨b, hbE⟩ := exists_normOneDifferential_eq_envelopingRestriction atlas hcalc E
    obtain ⟨B, hB, hb₁⟩ := hb f p hp b
    obtain ⟨B', hB', hb₂⟩ := hb (act a f) p (hbd f p hp) b
    refine ⟨max B B', hB.trans (le_max_left _ _), fun t ht x => ?_⟩
    have hx := Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN x.val).le (p : ℝ)
    exact ⟨(hbE (rt f t) x).le.trans ((hb₁ t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left B B') hx)),
      (hbE (rt (act a f) t) x).le.trans ((hb₂ t ht x).trans (mul_le_mul_of_nonneg_right (le_max_right B B') hx))⟩
  obtain ⟨B, hB, h₂⟩ := hb g n hn 1
  obtain ⟨B', hB', h₂'⟩ := hb (act a g) n (hbd g n hn) 1
  obtain ⟨m, hm, hmin⟩ := exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  let Bg := max B B' / m
  have hSecond : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ x : A₁,
      ‖ev (rt g t) x.val‖ ≤ C * H x.val ^ ((n + 1 : ℕ) : ℝ) ∧
      ‖ev (rt (act a g) t) x.val‖ ≤ C * H x.val ^ ((n + 1 : ℕ) : ℝ) := by
    refine ⟨Bg, div_nonneg (hB.trans (le_max_left _ _)) hm.le, fun t ht x => ?_⟩
    have hpow := Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN x.val).le (n : ℝ)
    have hx : max B B' * H x.val ^ (n : ℝ) ≤ Bg * H x.val ^ ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add_one, Real.rpow_add (adelicSourceNorm_pos F G rho hN x.val), Real.rpow_one]
      calc
        _ = Bg * (H x.val ^ (n : ℝ) * m) := by
          unfold Bg
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin x) hpow)
          (div_nonneg (hB.trans (le_max_left _ _)) hm.le)
    simp only [map_one, Module.End.one_apply] at h₂ h₂'
    exact ⟨(h₂ t ht x).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpow).trans hx),
      (h₂' t ht x).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hpow).trans hx)⟩
  have h := hder Tp hTp L hLc hLo p (n + 1) (Nat.succ_pos n)
    (fun t => ev (rt f t)) (fun t => ev (rt (act a f) t))
    (fun t => ev (rt g t)) (fun t => ev (rt (act a g) t)) 0 ε hε
    (fun t _ => ⟨hcont _, hcont _, hcont _⟩) (hjoint (act a f))
    (fun t _ => ⟨hinv _, hinv _, hinv _, hinv _⟩)
    (fun t _ => ⟨hcr f hLf t, hcr (act a f) hLdf t⟩) hFirst hSecond
    (fun t ht x => ⟨hderPoint f t ht x, hderPoint g t ht x⟩)
  simpa only [rt, h0, map_one, Module.End.one_apply] using h

end Langlands.Global.ArthurTruncation
