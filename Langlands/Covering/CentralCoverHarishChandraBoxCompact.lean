import Langlands.Covering.CentralCoverHarishChandraDirectionalGrowth
import Langlands.Covering.CentralCoverIwasawaCuspidalRestriction
import Langlands.Global.AdelicLocalFinitenessBoundaryLogBounds
import Langlands.Global.AdelicLocalFinitenessBoxOperators

/-! # Compact Harish-Chandra restrictions to covering boundary boxes -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.Analysis.OperatorIdeals Langlands.GroupScheme Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
open PositiveRealTorus StandardParabolicFamily StandardConstantTerm WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "P₀" => Standard.parabolicScheme 𝓕.i 𝓕.ν ∅
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "t₀" => torusToStandardParabolic F G 𝓕.T 𝓕.i 𝓕.ν
local notation "V" => RealCharacterDual F 𝓕.T.toGrp
local notation "H₀" => RealCharacterDual F P₀

private instance : IsClosedImmersion (p₀).hom.hom.left :=
  Standard.isClosedSubgroup_parabolicHom 𝓕.i 𝓕.ν ∅

private instance : IsAffine (P₀).X.left := isAffine_of_isAffineHom (p₀).hom.hom.left

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace H₀ := borel H₀
private local instance : BorelSpace H₀ := ⟨rfl⟩

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom 𝓕.i 𝓕.ν ∅) K) (hπ : IsFiniteCentralCovering π)

private theorem coverFrameMeasure_restrict_height (ell : H₀ → ℝ)
    (S₁ S₂ : Set H₀) (hS₂ : MeasurableSet S₂) :
    (coverFrameMeasure hK hπ ell S₁).restrict ((hK.height ∘ π) ⁻¹' S₂) =
      coverFrameMeasure hK hπ ell (S₁ ∩ S₂) := by
  have hm : MeasurableSet ((hK.height ∘ π) ⁻¹' S₂) :=
    (hK.continuous_height.comp hπ.isCoveringMap.continuous).measurable hS₂
  rw [coverFrameMeasure, coverFrameMeasure, restrict_withDensity hm, ← withDensity_indicator hm]
  congr 1
  funext x
  let H := hK.height ∘ π
  let weight (g : E) := ENNReal.ofReal (Real.exp (-2 * ell (H g)))
  change ((H ⁻¹' S₂).indicator ((H ⁻¹' S₁).indicator weight)) x =
    ((H ⁻¹' (S₁ ∩ S₂)).indicator weight) x
  rw [indicator_indicator, preimage_inter, inter_comm]

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (rho : MatrixRepresentation G (Fin N))
  (hcalc : AdelicDifferentialCommutator F G hG) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  [Fintype (simpleRelativeRoots 𝓕.i 𝓕.ν)] [DecidableEq (simpleRelativeRoots 𝓕.i 𝓕.ν)]
  {r : ℕ}

local notation "Growth[" R "," L "]" => UniformGrowthFrechetSpace hG hcalc rho π σ hN hrho R L
local notation "value[" R "," L "]" => UniformGrowthFrechetSpace.toFun hG hcalc rho π σ hN hrho R L
local notation "roots[" P "]" => (fun β : Δ => Subtype.val β ∈ Subtype.val (𝓕.finsetIndex P))
local notation "coords[" e "]" => (chamberCoords hK e ∘ π)

/-- For sufficiently large root and central weight rates, the folded components of a
Fréchet smoothing family have compact restrictions to the orthant boundary boxes. -/
def CoverHarishChandraBoxCompactStatement
    (dT : V ≃L[ℝ] H₀) (e : H₀ ≃L[ℝ] ((Δ → ℝ) × (Fin r → ℝ))) (step : Δ → ℝ) : Prop :=
  have := ‹DecidableEq (simpleRelativeRoots 𝓕.i 𝓕.ν)›;
  ∀ (hσ : IsRationalLift π σ),
  IsConnectedReductive G → IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ rT →
  (∀ h, dT h = realCharacterDualMap F 𝓕.T.toGrp P₀ t₀ h) →
  (∀ α, 0 < step α) →
  (∀ (h : V) (α : Δ), (e (dT h)).1 α = h α.val / step α) →
  (∀ h : V, (e (dT h)).2 = 0 → realCharacterDualMap F 𝓕.T.toGrp G 𝓕.i h = 0) →
  ∃ c : ℝ, 0 < c ∧
  ∀ (ra : Δ → ℝ) (rb : Fin r → ℝ), (∀ α, c ≤ ra α) → (∀ k, c ≤ rb k) →
  ∀ (τ : Δ → ℝ) (P : Finset (characterLattice 𝓕.T))
    (ε : Fin r → Bool) (m : ({β : Δ // ¬ roots[P] β} ⊕ Fin r) → ℕ)
    (R : ℝ), 0 ≤ R → ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∀ (X : Type w) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (smooth : X →L[ℂ] Growth[R,L]),
  let measure := (coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ (siegelWeight (chamberCoords hK e) ra rb τ)).restrict
    (orthantBox coords[e] τ roots[P] ε m)
  ∃ T : X →L[ℂ] Lp ℂ 2 measure, IsHilbertSchmidt T ∧ IsCompactOperator T ∧
    ∀ q : X, (T q : E → ℂ) =ᵐ[measure] j.foldedComponent hσ P (value[R,L] (smooth q))

theorem coverHarishChandraBoxCompact
    (dT : V ≃L[ℝ] H₀) (e : H₀ ≃L[ℝ] ((Δ → ℝ) × (Fin r → ℝ))) (step : Δ → ℝ) :
    CoverHarishChandraBoxCompactStatement.{u, v, w} j hK hπ rT hG rho hcalc hN hrho dT e step := by
  intro hσ hRed hsetup hd hstep hRoot hCen
  obtain ⟨I, hI, ⟨eI⟩⟩ := hsetup.1.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨a, c, -, hc, hlog, hCompact⟩ := j.coverIwasawaCuspidalRestriction
    rT I eI hG hcalc rho hπ hσ hsetup hN K hK
  let f := dT.trans e
  obtain ⟨Zχ, -, hSpan, hBounds⟩ := adelicLocalFinitenessBoundaryLogBounds F 𝓕.i 𝓕.ν f step
    hRed hsetup.1 hsetup.2.1 hstep hRoot hCen
  let J : ((Δ → ℝ) × (Fin r → ℝ)) →L[ℝ] (I → ℝ) :=
    (e.symm.trans (dT.symm.trans (dualCoordinatesContinuousEquiv F 𝓕.T I eI))).toContinuousLinearMap
  have hdlog (H : H₀) : dT (characterLog F 𝓕.T.toGrp (a H).val) = H := by
    rw [hd, ← characterLog_map]
    exact hlog H
  have hJ (H : H₀) : positiveLogCoordinates F I eI (a H) = J (e H) := by
    change dualCoordinatesContinuousEquiv F 𝓕.T I eI (characterLog F 𝓕.T.toGrp (a H).val) =
      dualCoordinatesContinuousEquiv F 𝓕.T I eI (dT.symm (e.symm (e H)))
    rw [e.symm_apply_apply, ← dT.symm_apply_apply (characterLog F 𝓕.T.toGrp (a H).val), hdlog]
  let rate := max 1 (c * ‖J‖)
  refine ⟨rate, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ra rb hra hrb τ P ε m R hR L hL X _ _ _ smooth
  let box := orthantBox (id : (Δ → ℝ) × (Fin r → ℝ) → _) τ roots[P] ε m
  let S := boxHeightRegion (⇑e) τ roots[P] ε m
  let ell := localFinitenessLogWeight ra rb ∘ e
  have hell : Continuous ell := (continuous_localFinitenessLogWeight ra rb).comp e.continuous
  have hS₁ : MeasurableSet (e ⁻¹' siegelRegion τ) :=
    e.continuous.measurable (measurableSet_siegelRegion τ)
  have hS₂ : MeasurableSet (e ⁻¹' box) :=
    e.continuous.measurable (measurableSet_orthantBox_id τ roots[P] ε m)
  have hS : MeasurableSet S := hS₁.inter hS₂
  let κ : Δ → ℝ := fun α => if h : roots[P] α then 0 else τ α + m (Sum.inl ⟨α, h⟩)
  let m' : Fin r → ℝ := fun k => m (Sum.inr k) + 1
  have hSlab : ∀ H ∈ S, let x := e H
      (∀ α, τ α ≤ x.1 α) ∧ (∀ α, ¬ roots[P] α → x.1 α ≤ κ α) ∧ (∀ k, |x.2 k| ≤ m' k) := by
    intro H hH
    obtain ⟨hreg, hb⟩ := hH
    let y := e H
    have hreg' : ∀ α, τ α < y.1 α := hreg
    have hb' : ∀ k, 0 < orthantHeight id τ roots[P] ε k y ∧
        orthantHeight id τ roots[P] ε k y ≤ m k := hb
    refine ⟨fun α => (hreg' α).le, fun α hα => ?_, fun k => ?_⟩
    · have h := (hb' (Sum.inl ⟨α, hα⟩)).2
      simp only [orthantHeight, Sum.elim_inl, id] at h
      simp only [κ, hα, dite_false]
      linarith
    · have h := hb' (Sum.inr k)
      simp only [orthantHeight, Sum.elim_inr, id, orthantCoord] at h
      have hm0 : (0 : ℝ) ≤ m (Sum.inr k) := Nat.cast_nonneg _
      simp only [m']
      split_ifs at h
      · rw [abs_le]; constructor <;> linarith [h.1, h.2]
      · rw [abs_le]; constructor <;> linarith [h.1, h.2]
  let D : ℝ := ∑ α, 2 * ra α * |τ α|
  have hWeight (H : H₀) (hH : H ∈ S) :
      c * ‖positiveLogCoordinates F I eI (a H)‖ ≤ 2 * ell H + 2 * D := by
    have h₁ := J.le_opNorm (e H)
    have h₂ := localFinitenessLogWeight_norm_le ra τ rb
      (mul_nonneg hc.le (norm_nonneg J)) (fun α => (le_max_right _ _).trans (hra α))
      (fun k => (le_max_right _ _).trans (hrb k)) (e H) (hSlab H hH).1
    have h : c * ‖positiveLogCoordinates F I eI (a H)‖ ≤ ell H + D := by
      rw [hJ]
      exact (mul_le_mul_of_nonneg_left h₁ hc.le).trans (by rwa [← mul_assoc])
    have h₀ : 0 ≤ c * ‖positiveLogCoordinates F I eI (a H)‖ := mul_nonneg hc.le (norm_nonneg _)
    linarith
  obtain ⟨bLog, B, hB, hBounds⟩ := hBounds (𝓕.finsetIndex P).val τ κ m'
  let b₀ : ℝ≥0 := ⟨Real.exp bLog, (Real.exp_pos _).le⟩
  let b := Units.mk0 b₀ (fun hb => Real.exp_ne_zero bLog (congrArg (fun x : ℝ≥0 => (x : ℝ)) hb))
  have hBoundary (H : H₀) (hH : H ∈ S) :
      let a₀ := a H
      (∀ α ∈ Δ, b ≤ normCharacter F 𝓕.T α a₀) ∧
      (∀ χ ∈ Zχ, |logNormHom F 𝓕.T a₀.val χ| ≤ B) ∧
      (∀ α ∈ Δ \ (𝓕.finsetIndex P).val, |logNormHom F 𝓕.T a₀.val α| ≤ B) := by
    let a₀ := a H
    let h := characterLog F 𝓕.T.toGrp a₀.val
    have he : e H = f h := by change e H = e (dT h); rw [hdlog]
    have hSl := hSlab H hH
    obtain ⟨hLo, hAux, hOther⟩ := hBounds h (e H) he hSl.1 hSl.2.1 hSl.2.2
    refine ⟨?_, hAux, hOther⟩
    intro α hα
    apply NNReal.coe_le_coe.mp
    change Real.exp bLog ≤ ((normCharacter F 𝓕.T α a₀ : ℝ≥0) : ℝ)
    have hp : 0 < ((normCharacter F 𝓕.T α a₀ : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (normCharacter F 𝓕.T α a₀).ne_zero)
    have hl : h α = Real.log ((normCharacter F 𝓕.T α a₀ : ℝ≥0) : ℝ) := rfl
    simpa only [hl, Real.exp_log hp] using Real.exp_le_exp.mpr (hLo α hα)
  obtain ⟨ev, hev, hf, hinv, hRight, hCusp, hGrow⟩ :=
    j.coverHarishChandraDirectionalGrowth hG hcalc rho hN hrho R L hπ hσ hL hR X smooth P
  obtain ⟨T, hHS, hT, hTae⟩ := hCompact (𝓕.finsetIndex P) Zχ hSpan b B hB ell hell S hS (2 * D)
    hWeight hBoundary L hL X ev hf (fun q => (hinv q).1) (fun q => (hinv q).2)
    hRight hCusp R hR (fun s => hGrow (adelicDirectionalWordEnveloping hG s))
  have hbox : orthantBox coords[e] τ roots[P] ε m = (hK.height ∘ π) ⁻¹' (e ⁻¹' box) := by
    rw [orthantBox_eq_preimage]
    rfl
  have hframe : coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ
      (siegelWeight (chamberCoords hK e) ra rb τ) =
      coverFrameMeasure hK hπ ell (e ⁻¹' siegelRegion τ) := by
    simp only [coverStandardWeightedHaar, coverFrameMeasure, ell, chamberDensity_eq_siegelWeight]
  have hmeasure : (coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ
      (siegelWeight (chamberCoords hK e) ra rb τ)).restrict (orthantBox coords[e] τ roots[P] ε m) =
      coverFrameMeasure hK hπ ell S := by
    rw [hframe, hbox, coverFrameMeasure_restrict_height hK hπ ell _ _ hS₂]
    rfl
  let Q (measure : Measure E) : Prop :=
    ∃ B : X →L[ℂ] Lp ℂ 2 measure, IsHilbertSchmidt B ∧ IsCompactOperator B ∧
      ∀ q : X, (B q : E → ℂ) =ᵐ[measure] j.foldedComponent hσ P (value[R,L] (smooth q))
  have hQ : Q (coverFrameMeasure hK hπ ell S) :=
    ⟨T, hHS, hT, fun q => (hTae q).trans (Eventually.of_forall fun x => hev x q)⟩
  exact Eq.mpr (congrArg Q hmeasure) hQ

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
