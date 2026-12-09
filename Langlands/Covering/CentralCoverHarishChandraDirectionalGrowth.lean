import Langlands.Covering.CentralCoverConstantTermDifferentiation
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverRelativeCuspidalConstantTerm
import Langlands.Covering.CentralCoverUniformGrowthClosed

/-! # Smoothness and directional growth of folded covering components -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth
open StandardParabolicFamily WeightedSiegel HarishChandraDecomposition

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "rad[" P "]" => (𝓕.iU P ≫ 𝓕.p P)
local notation "U[" P "]" => SubgroupFunctor.range rad[P]
local notation "V[" P "]" => adelicPoints F G U[P]
local notation "Q[" P "]" => AdelicSubgroupPoints.RationalQuotient F G U[P]
local notation "Γ[" P "]" => AdelicSubgroupPoints.rationalSubgroup F G U[P]
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)

private theorem compact_representedRadicalQuotient (P : Idx) : CompactSpace Q[P] := by
  have h := (𝓕.isUnipotentRadical P).isGeometricUnipotentRadical
  exact compactSpace_rationalQuotient_range_unipotent F rad[P] h.2.1 h.2.2.1 h.2.2.2.1

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem leftInvariant_minimal_of_rational {f : E → ℂ}
    (hf : IsLeftInvariantUnder σ.range f) : IsLeftInvariantUnder Λ f := by
  rintro _ ⟨q, rfl⟩ x
  exact hf _ ⟨_, rfl⟩ x

variable {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "height" => adelicHeight F G rho
local notation "𝔉" => UniformGrowthFrechetSpace hG hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hG hcalc rho π σ hN hrho R L
local notation "UEA" => AdelicEnvelopingAlgebra F G hG

omit [IsTopologicalGroup E] in
private theorem representedRadical_constantTerm_bound (P : Idx) (hN : 0 < N) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : E → ℂ), IsLeftInvariantUnder σ.range f →
      ∀ M : ℝ, 0 ≤ M → (∀ x, ‖f x‖ ≤ M * height (π x) ^ R) →
      ∀ x, ‖coverSubgroupConstantTerm rad[P] (j.representedRadicalLift P) f x‖ ≤
        B * M * height (π x) ^ R := by
  let l := j.representedRadicalLift P
  have hl := j.isLift_representedRadicalLift P
  let closed : IsClosed (V[P] : Set A) := isClosed_adelicPoints_range F G rad[P]
  let : IsClosed (V[P] : Set A) := closed
  let : LocallyCompactSpace V[P] := closed.locallyCompactSpace
  let : CompactSpace Q[P] := compact_representedRadicalQuotient P
  let : BorelSpace Q[P] := rationalQuotientBorelSpace F G U[P]
  let measure := normalizedRationalQuotientHaarMeasure F G U[P]
  let : IsProbabilityMeasure measure := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[P]
  obtain ⟨K, hK, hcover⟩ := LeftCosetSpace.exists_isCompact_cover Γ[P]
  obtain ⟨C, hC⟩ := (hK.image ((continuous_adelicHeight F G rho hN).comp
    (continuous_subtype_val : Continuous ((↑) : V[P] → A)))).bddAbove
  let C₀ := max 1 C
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans (le_max_left _ _)
  refine ⟨C₀ ^ R, Real.rpow_nonneg hC₀ _, fun f hf M hM hpoint x => ?_⟩
  let a := coverConstantTermIntegrand rad[P] hl hf x
  have heq : coverSubgroupConstantTerm rad[P] l f x = ∫ q, a q ∂measure := by
    exact integral_congr_ae (Eventually.of_forall fun q => congrArg a (Quotient.out_eq q))
  rw [heq]
  have hbound (q : Q[P]) : ‖a q‖ ≤ C₀ ^ R * M * height (π x) ^ R := by
    obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective Γ[P] q
    obtain ⟨δ, hδ, hu⟩ := hcover u
    rw [← LeftCosetSpace.mk_subgroup_mul Γ[P] ⟨δ, hδ⟩ u]
    let b := δ * u
    change ‖f (l b * x)‖ ≤ _
    have hb : height b.val ≤ C₀ := (hC ⟨b, hu, rfl⟩).trans (le_max_right _ _)
    have hprod : height (π (l b * x)) ≤ C₀ * height (π x) := by
      rw [map_mul, hl.lift]
      exact (adelicHeight_mul_le F G rho hN _ _).trans
        (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (one_le_adelicHeight F G rho hN _)))
    calc
      ‖f (l b * x)‖ ≤ M * height (π (l b * x)) ^ R := hpoint _
      _ ≤ M * (C₀ * height (π x)) ^ R := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) hprod hR) hM
      _ = C₀ ^ R * M * height (π x) ^ R := by
        rw [Real.mul_rpow hC₀ (zero_le_one.trans (one_le_adelicHeight F G rho hN _))]
        ring
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans_eq (by simp [Measure.real_def])

variable {B : Type w} [NormedAddCommGroup B] [NormedSpace ℂ B]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem cover_directional_growth (smooth : B →L[ℂ] 𝔉)
    (hf : ∀ q : B, IsSmoothFunction π (value (smooth q)))
    (hπ : IsFiniteCentralCovering π) (hR : 0 ≤ R) (D : UEA) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : B) x,
      ‖coverEnvelopingValue hcalc (hf q) D x‖ ≤
        C * height (π x) ^ R * ‖q‖ := by
  let T := (weightedDerivativeCLM hG hcalc rho π σ hN hrho R L hπ.isCoveringMap D).comp smooth
  refine ⟨‖T‖, norm_nonneg _, fun q x => ?_⟩
  obtain ⟨s, hs⟩ := (hf q).2.1 x
  let weight := adelicSourceNorm F G rho (π x) ^ R
  have hpos : 0 < adelicSourceNorm F G rho (π x) := adelicSourceNorm_pos F G rho hN (π x)
  have hw : 0 < weight := Real.rpow_pos_of_pos hpos _
  have hle : adelicSourceNorm F G rho (π x) ≤ height (π x) := by
    rw [adelicHeight_eq_scalar_mul_sourceNorm]
    exact le_mul_of_one_le_left hpos.le (one_le_pow₀ (by exact_mod_cast hN))
  have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero (T q) x
  change ‖weightedDerivative hG hcalc rho π σ hN hrho R L D (smooth q) x‖ ≤ ‖T q‖ at hb
  rw [weightedDerivative_apply_of_isArchimedeanSlice hG hcalc rho π σ hN hrho R L
    hπ.isCoveringMap D (smooth q) x hs, ← coverEnvelopingValue_of_slice hcalc hπ (hf q) D hs] at hb
  change ‖coverEnvelopingValue hcalc (hf q) D x * (weight : ℂ)⁻¹‖ ≤ ‖T q‖ at hb
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← div_eq_mul_inv] at hb
  calc
    ‖coverEnvelopingValue hcalc (hf q) D x‖ ≤ ‖T q‖ * weight := (div_le_iff₀ hw).mp hb
    _ ≤ (‖T‖ * ‖q‖) * height (π x) ^ R :=
      mul_le_mul (T.le_opNorm q) (Real.rpow_le_rpow hpos.le hle hR) hw.le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem coverEnvelopingValue_congr_fun {f g : E → ℂ}
    (hf : IsSmoothFunction π f) (hg : IsSmoothFunction π g) (h : f = g) (D : UEA) :
    coverEnvelopingValue hcalc hf D = coverEnvelopingValue hcalc hg D := by
  subst g
  rfl

private theorem constantTerm_directional_growth (smooth : B →L[ℂ] 𝔉)
    (hπ : IsFiniteCentralCovering π) (hL : IsFiniteLevelSubgroup π L) (hR : 0 ≤ R) (P : Idx) :
    let f : B → E → ℂ := fun q => value (smooth q)
    let fct : B → E → ℂ := fun q => j.constantTerm P (f q)
    ∃ hf : ∀ q : B, IsSmoothFunction π (fct q),
      (∀ q : B, IsRightInvariantUnder L (fct q)) ∧
      ∀ D : UEA, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : B) x,
        ‖coverEnvelopingValue hcalc (hf q) D x‖ ≤ C * height (π x) ^ R * ‖q‖ := by
  intro f fct
  let l := j.representedRadicalLift P
  have hl := j.isLift_representedRadicalLift P
  have hfs (q : B) : IsSmoothFunction π (f q) :=
    UniformGrowthFrechetSpace.isSmoothFunction hG hcalc rho π σ hN hrho R L hL (smooth q)
  have hfσ (q : B) : IsLeftInvariantUnder σ.range (f q) := (smooth q).property.1
  have hfL (q : B) : IsRightInvariantUnder L (f q) := (smooth q).property.2.2.1
  have hdiff (q : B) := coverConstantTermDifferentiation F G (𝓕.U P) rad[P]
    (compact_representedRadicalQuotient P) E π d hG hcalc hπ l hl.continuous (f q) (hfs q)
    (j.representedRadicalLift_rational_invariant P (leftInvariant_minimal_of_rational (hfσ q)))
  choose hs hder _ using hdiff
  have hEq (q : B) : coverSubgroupConstantTerm rad[P] l (f q) = fct q :=
    j.coverSubgroupConstantTerm_representedRadicalLift P (f q)
  let hct (q : B) : IsSmoothFunction π (fct q) := hEq q ▸ hs q
  refine ⟨hct, fun q => ?_, fun D => ?_⟩
  · rw [← hEq q]
    intro y hy x
    unfold coverSubgroupConstantTerm
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change f q (l (Quotient.out u) * (x * y)) = f q (l (Quotient.out u) * x)
      rw [← mul_assoc, hfL q y hy]
  obtain ⟨C, hC, hpoint⟩ := cover_directional_growth hG hcalc rho hN hrho R L smooth hfs hπ hR D
  obtain ⟨D₀, hD₀, hbound⟩ := representedRadical_constantTerm_bound j rho R P hN hR
  refine ⟨D₀ * C, mul_nonneg hD₀ hC, fun q x => ?_⟩
  let g := coverEnvelopingValue hcalc (hfs q) D
  have hg (b : E) (hb : b ∈ σ.range) (y : E) : g (b * y) = g y := by
    have h := coverEnvelopingValue_left_covariant hcalc hπ (hfs q) D b 1
      (fun z => by rw [hfσ q b hb z, one_mul]) y
    simpa only [one_mul] using h
  have he : coverEnvelopingValue hcalc (hct q) D = coverSubgroupConstantTerm rad[P] l g :=
    (coverEnvelopingValue_congr_fun hG hcalc (hct q) (hs q) (hEq q).symm D).trans (hder q D)
  rw [he]
  have hpoint' (y : E) : ‖g y‖ ≤ (C * ‖q‖) * height (π y) ^ R := by
    rw [mul_right_comm]
    exact hpoint q y
  have hb := hbound g hg (C * ‖q‖) (mul_nonneg hC (norm_nonneg _)) hpoint' x
  exact hb.trans_eq (by ring)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem smooth_cover_finsetSum (hπ : IsFiniteCentralCovering π)
    (hL : IsFiniteLevelSubgroup π L) {I : Type u} (s : Finset I) (c : I → ℂ) (f : I → E → ℂ)
    (hf : ∀ i, IsSmoothFunction π (f i)) (hfL : ∀ i, IsRightInvariantUnder L (f i)) :
    ∃ hs : IsSmoothFunction π (∑ i ∈ s, c i • f i),
      IsRightInvariantUnder L (∑ i ∈ s, c i • f i) ∧
      ∀ D : UEA, coverEnvelopingValue hcalc hs D = ∑ i ∈ s, c i • coverEnvelopingValue hcalc (hf i) D := by
  let a (i : I) (x : E) := Classical.choose ((hf i).2.1 x)
  let b (x : E) : InfinitePlotSmoothFunctions F G := ∑ i ∈ s, c i • a i x
  have ha (i : I) (x : E) : IsArchimedeanSlice π (f i) x (a i x).val :=
    Classical.choose_spec ((hf i).2.1 x)
  have hSlice (x : E) : IsArchimedeanSlice π (∑ i ∈ s, c i • f i) x (b x).val := by
    filter_upwards [(eventually_all_finset s).2 fun i _ => ha i x] with y hy z hz
    simp only [b, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i hi => congrArg (c i • ·) (hy i hi z hz)
  have hright : IsRightInvariantUnder L (∑ i ∈ s, c i • f i) := by
    intro y hy x
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hfL i y hy x)
  have hcont : Continuous (∑ i ∈ s, c i • f i) := by
    change Continuous (fun x => (∑ i ∈ s, c i • f i) x)
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const : Continuous (fun _ : E => c i)).smul (hf i).1
  let hs : IsSmoothFunction π (∑ i ∈ s, c i • f i) :=
    ⟨hcont, fun x => ⟨b x, hSlice x⟩, ⟨L, hL, hright⟩⟩
  refine ⟨hs, hright, fun D => funext fun x => ?_⟩
  rw [coverEnvelopingValue_of_slice hcalc hπ hs D (hSlice x)]
  simp only [b, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (c i • ·) (coverEnvelopingValue_of_slice hcalc hπ (hf i) D (ha i x)).symm

/-- Evaluation of a folded component of a continuous linear Fréchet family is a continuous
linear form at each point. The family has a common exponent for all its enveloping derivatives
and has the invariances and relative cuspidality of its standard index. -/
def CoverHarishChandraDirectionalGrowthStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → ∀ hσ : IsRationalLift π σ,
    IsFiniteLevelSubgroup π L → 0 ≤ R →
  ∀ (X : Type w) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (smooth : X →L[ℂ] 𝔉) (P : Finset (characterLattice 𝓕.T)),
  ∃ (ev : E → X →L[ℂ] ℂ),
    (∀ x q, ev x q = j.foldedComponent hσ P (value (smooth q)) x) ∧
    ∃ hf : ∀ q : X, IsSmoothFunction π (fun x => ev x q),
      (∀ q : X, IsLeftInvariantUnder Λ (fun x => ev x q) ∧
        IsLeftInvariantUnder (j.lift (𝓕.finsetIndex P)).range (fun x => ev x q)) ∧
      (∀ q : X, IsRightInvariantUnder L (fun x => ev x q)) ∧
      (∀ q : X, j.IsCuspidalAlong (𝓕.finsetIndex P) (fun x => ev x q)) ∧
      ∀ D : UEA, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : X) x,
        ‖coverEnvelopingValue hcalc (hf q) D x‖ ≤ C * height (π x) ^ R * ‖q‖

theorem coverHarishChandraDirectionalGrowth :
    CoverHarishChandraDirectionalGrowthStatement.{u, v, w} j hG hcalc rho hN hrho R L := by
  intro hπ hσ hL hR X _ _ smooth P
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let f (q : X) : E → ℂ := value (smooth q)
  have hfσ (q : X) : IsLeftInvariantUnder σ.range (f q) := (smooth q).property.1
  have hfΛ (q : X) : IsLeftInvariantUnder Λ (f q) := leftInvariant_minimal_of_rational (hfσ q)
  have hf (q : X) : Continuous (f q) := (smooth q).property.2.1
  let fct (S : Finset (characterLattice 𝓕.T)) (q : X) : E → ℂ :=
    j.constantTerm (𝓕.finsetIndex S) (f q)
  have hct (S : Finset (characterLattice 𝓕.T)) :
      ∃ hs : ∀ q : X, IsSmoothFunction π (fct S q),
        (∀ q : X, IsRightInvariantUnder L (fct S q)) ∧
        ∀ D : UEA, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : X) x,
          ‖coverEnvelopingValue hcalc (hs q) D x‖ ≤ C * height (π x) ^ R * ‖q‖ :=
    constantTerm_directional_growth j hG hcalc rho hN hrho R L smooth hπ hL hR (𝓕.finsetIndex S)
  choose hsct hsctL hctD using hct
  let c (S : Finset (characterLattice 𝓕.T)) := (-1 : ℂ) ^ (P \ S).card
  let g (q : X) : E → ℂ := ∑ S ∈ P.powerset, c S • fct S q
  have hFold (q : X) : j.foldedComponent hσ P (f q) = g q := by
    unfold foldedComponent alternatingSum g
    refine Finset.sum_congr rfl fun S _ => congrArg (c S • ·) ?_
    exact j.foldedConstantTerm_eq_constantTerm hπ hσ S (hf q).measurable (hfΛ q)
  let evalCT (S : Finset (characterLattice 𝓕.T)) (x : E) : X →L[ℂ] ℂ := by
    let M := 𝓕.finsetIndex S
    letI : CompactSpace Q[M] := compact_representedRadicalQuotient M
    exact (UniformGrowthFrechetSpace.constantTermEvaluation rad[M] hG hcalc rho hN hrho R L
      hπ.isCoveringMap (j.isLift_representedRadicalLift M) x).comp smooth
  have hevalCT (S : Finset (characterLattice 𝓕.T)) (x : E) (q : X) : evalCT S x q = fct S q x := by
    change coverSubgroupConstantTerm rad[𝓕.finsetIndex S]
      (j.representedRadicalLift (𝓕.finsetIndex S)) (f q) x = fct S q x
    rw [j.coverSubgroupConstantTerm_representedRadicalLift]
  let ev (x : E) : X →L[ℂ] ℂ := ∑ S ∈ P.powerset, c S • evalCT S x
  have hevg (q : X) : (fun x => ev x q) = g q := by
    funext x
    simp only [ev, g, sum_apply, smul_apply,
      Finset.sum_apply, Pi.smul_apply, hevalCT]
  have hevFold (q : X) : (fun x => ev x q) = j.foldedComponent hσ P (f q) :=
    (hevg q).trans (hFold q).symm
  have hsum (q : X) := smooth_cover_finsetSum hG hcalc L hπ hL P.powerset c
    (fun S => fct S q) (fun S => hsct S q) (fun S => hsctL S q)
  choose hgs hgr hgD using hsum
  let hes (q : X) : IsSmoothFunction π (fun x => ev x q) := (hevg q).symm ▸ hgs q
  refine ⟨ev, fun x q => congrFun (hevFold q) x, hes, ?_, ?_, ?_, fun D => ?_⟩
  · intro q
    rw [hevFold q]
    apply j.foldedComponent_invariant hπ hσ P (f q)
    intro S
    rw [j.foldedConstantTerm_eq_constantTerm hπ hσ S (hf q).measurable (hfΛ q)]
    exact j.constantTerm_invariant hπ hσ (𝓕.finsetIndex S) (hf q).measurable (hfΛ q)
  · intro q
    rw [hevg q]
    exact hgr q
  · intro q
    rw [hevFold q]
    exact j.isCuspidalAlong_foldedComponent hπ hσ P (hf q) (hfΛ q)
  choose C hC hD using fun S => hctD S D
  let M := ∑ S ∈ P.powerset, ‖c S‖ * C S
  have hM : 0 ≤ M := Finset.sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (hC S)
  refine ⟨M, hM, fun q x => ?_⟩
  rw [coverEnvelopingValue_congr_fun hG hcalc (hes q) (hgs q) (hevg q) D, hgD q D]
  simp only [Finset.sum_apply, Pi.smul_apply]
  calc
    _ ≤ ∑ S ∈ P.powerset, ‖c S • coverEnvelopingValue hcalc (hsct S q) D x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ S ∈ P.powerset, (‖c S‖ * C S) * (height (π x) ^ R * ‖q‖) :=
      Finset.sum_le_sum fun S _ => by
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hD S q x).trans_eq (mul_assoc _ _ _)) (norm_nonneg _)
    _ = M * height (π x) ^ R * ‖q‖ := by rw [← Finset.sum_mul, ← mul_assoc]

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
