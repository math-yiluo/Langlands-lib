import Langlands.Global.AdelicSplitProfileDerivative
import Langlands.Global.AdelicSliceOperatorAutomorphy
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # The constant-term exponent labels under right enveloping differentiation -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  ConstantTermDecay Langlands.Geometry.Manifold

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (fam : StandardParabolicFamily F G) {P R : StandardIndex F G fam.i fam.ν}

local notation "A" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "IG" => 𝓘(ℝ, W)
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "D" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Γ[" J "]" => parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)
local notation "word" => adelicDirectionalWordEnveloping hsmooth
local notation "param" => ComplexCharacterParameter F (fam.P R)
local notation "logspace" => RealCharacterDual F (fam.P R)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem adelicSliceOperatorValue_word (w : List W) {f : A → ℂ}
    (hf : IsAdelicSmoothFunction F G f) :
    adelicSliceOperatorValue hf (D (word w)) = adelicIteratedDirectionalValue hsmooth w f := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  have he (b : Gf) (x : G∞) :
      List.foldr (groupDirectionalValue IG) (adelicSmoothSlice hf b).val w x =
        adelicIteratedDirectionalValue hsmooth w f (pair F G x b) := by
    induction w generalizing x with
    | nil => rfl
    | cons X w ih =>
      simp only [List.foldr_cons, adelicIteratedDirectionalValue_cons, adelicDirectionalValue_pair,
        funext ih]
  funext x
  rw [← pair_projections F G x, adelicSliceOperatorValue_pair, plotSmoothEnvelopingAction_word_eval]
  exact he _ _

set_option maxHeartbeats 3150000 in
/-- The derivative of a function with a split profile has a split profile
with the same finite frequencies and the same polynomial degree bound. -/
theorem HasSplitOrbitProfile.envelopingSliceOperator
    {E : Finset (logspace →ₗ[ℝ] ℂ)} {n : ℕ} {f : A → ℂ}
    (h : fam.HasSplitOrbitProfile R E n f) (hf : IsAdelicSmoothFunction F G f) (a : U) :
    fam.HasSplitOrbitProfile R E n (adelicSliceOperatorValue hf (D a)) := by
  obtain ⟨c, hc⟩ := exists_adelicDirectionalWordExpansion hsmooth a
  let v (s : List W) := Langlands.Global.adelicIteratedDirectionalValue hsmooth s f
  have hv (s : List W) : fam.HasSplitOrbitProfile R E n (v s) :=
    h.adelicIteratedDirectionalValue fam R hf hsmooth s
  have he : adelicSliceOperatorValue hf (D a) =
      fun x => ∑ s ∈ c.support, c s * v s x := by
    funext x
    let L : U →ₗ[ℂ] ℂ :=
      (LinearMap.proj (infinite F G x)).comp ((S).subtype.comp
        ((LinearMap.applyₗ (adelicSmoothSlice hf (finite F G x))).comp (D).toLinearMap))
    have hL (s : List W) : L (word s) = v s x :=
      congrFun (adelicSliceOperatorValue_word hsmooth hcalc s hf) x
    change L a = _
    rw [← hc]
    simp only [Finsupp.sum, map_sum, map_smul, hL, smul_eq_mul]
  rw [he]
  exact hasSplitOrbitProfile_sum fam R c.support c v (fun s _ => hv s)

set_option maxHeartbeats 3250000 in
/-- Right enveloping differentiation of a regular function preserves
the supplied constant-term split profile. -/
theorem constantTerm_hasSplitOrbitProfile_enveloping (hRP : R ≤ P)
    {E : Finset (logspace →ₗ[ℝ] ℂ)} {n : ℕ} {f : A → ℂ}
    (hf : IsAdelicSmoothFunction F G f) (hinv : IsLeftInvariantUnder F G Γ[P] f)
    (h : fam.HasSplitOrbitProfile R E n (fam.constantTerm R f)) (a : U) :
    fam.HasSplitOrbitProfile R E n (fam.constantTerm R (adelicSliceOperatorValue hf (D a))) := by
  obtain ⟨L, hL, hl⟩ := hf.2.2
  have hreg : fam.IsRegularOn P L f := ⟨hf.1, hf.2.1, hinv, hl⟩
  have hctSmooth (b : Gf) :
      functionInfiniteSlice F G (fam.constantTerm R f) b ∈ S :=
    ((fam.isRegularOn_derivative hsmooth hRP hL hreg).2 b).1
  have hctLevel (l : Gf) (hlL : l ∈ L) (x : A) :
      fam.constantTerm R f (x * ofFinite F G l) = fam.constantTerm R f x := by
    unfold constantTerm subgroupConstantTerm
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      beta_reduce
      rw [← mul_assoc, hl l hlL]
  have hct : IsAdelicSmoothFunction F G (fam.constantTerm R f) :=
    ⟨(fam.constantTerm_continuous_and_invariant hRP hf.1 hinv).1, hctSmooth, L, hL, hctLevel⟩
  obtain ⟨fa, hfa, hfaSlice, hCT⟩ := fam.constantTerm_envelopingAction hsmooth hRP hL hcalc a f hreg
  have hE : adelicSliceOperatorValue hf (D a) = fa := by
    funext x
    rw [← pair_projections F G x, adelicSliceOperatorValue_pair]
    exact congrArg (fun s : S => s.val (infinite F G x)) (hfaSlice (finite F G x))
  have he : adelicSliceOperatorValue hct (D a) = fam.constantTerm R fa := by
    funext x
    rw [← pair_projections F G x, adelicSliceOperatorValue_pair]
    exact congrArg (fun s : S => s.val (infinite F G x))
      (hCT (finite F G x) (hctSmooth (finite F G x))
        ((fam.isRegularOn_derivative hsmooth hRP hL hfa).2 (finite F G x)).1)
  rw [hE, ← he]
  exact h.envelopingSliceOperator hsmooth hcalc fam hct a

/-- In the right-differentiated constant term the same labels index a
polynomial-orbit decomposition of the same degree bound. -/
theorem exists_constantTerm_enveloping_decomposition (hRP : R ≤ P)
    {I : Type*} [Fintype I] (lam : I → param) {n : ℕ} {f : A → ℂ}
    (hf : IsAdelicSmoothFunction F G f) (hinv : IsLeftInvariantUnder F G Γ[P] f)
    (a : U) (v : I → A → ℂ)
    (hv : ∀ i, fam.HasPolynomialOrbit R (lam i) n (v i))
    (hdec : fam.constantTerm R f = ∑ i, v i) :
    ∃ v' : I → A → ℂ, (∀ i, fam.HasPolynomialOrbit R (lam i) n (v' i)) ∧
      fam.constantTerm R (adelicSliceOperatorValue hf (D a)) = ∑ i, v' i := by
  have hp := hasSplitOrbitProfile_of_decomposition fam R hv
  rw [← hdec] at hp
  have hpa := constantTerm_hasSplitOrbitProfile_enveloping hsmooth hcalc fam hRP hf hinv hp a
  exact hpa.exists_decomposition_with_labels fam R lam

end Langlands.Global.StandardParabolicFamily
