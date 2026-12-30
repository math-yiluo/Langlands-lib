import Langlands.Stabilization.Local.WeightedReal.FaceComparison
import Langlands.Stabilization.Local.WeightedReal.ModifiedProductProof
import Langlands.Stabilization.Local.WeightedReal.HeightFamilyProof

/-! # Comparison of the perturbation sums by integration of the weights -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace FaceSum

private lemma integrate {I Y : Type} [Fintype I] [MeasurableSpace Y] {mY : Measure Y}
    {f : I → Y → ℂ} (h : ∀ i, Integrable (f i) mY) (D : ℂ) (c : I → ℂ) :
    (∑ i, c i * (D * ∫ y, f i y ∂mY)) = D * ∫ y, ∑ i, c i * f i y ∂mY := by
  rw [integral_finsetSum _ (f := fun i y => c i * f i y) (fun i _ => (h i).const_mul (c i)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_left_comm]

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E] [BorelSpace E]
  (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)

private lemma density_sum (hh : HeightFamilyStatement X) (hx : X.IsHeightCompatible)
    (f : rationalPoints G → ℂ) (H : a) (r : Finset E → StrongDual ℝ a → ℂ)
    (g : rationalPoints G) :
    (∑ L : leviSpaces R a, leviCorrection R a L.val r *
      X.density w p f H L (Quotient.mk _ g)) =
    weightedOrbit (rationalTwist θ) (D.point (X.exp H * p)) (X.perturbation_le p H) w f
      (Quotient.mk _ g) *
      ∑ L ∈ leviSpaces R a, leviCorrection R a L r *
        familyZeroValue R L (inducedFamily R L a (X.heightFamilyAt g)) := by
  rw [← Finset.sum_attach (leviSpaces R a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [(hh hx g).2 L, RealJData.density, RealJData.quotientWeight, descend_mk, mul_left_comm]

variable [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)] (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
  [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

private lemma original (hh : HeightFamilyStatement X) (hx : X.IsHeightCompatible)
    (H : a) (hint : ∀ L : leviSpaces R a,
      Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν)
    (h₀ : (∅ : Finset E) ∈ faces R a) :
    X.arthurSum w p dg dh f H = X.arthurFaceIntegral w p dg dh f ⟨∅, h₀⟩ H := by
  unfold RealJData.arthurSum RealJData.perturbationSum RealJData.perturbedJ
    RealJData.arthurFaceIntegral
  rw [integrate hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    dsimp only
    rw [density_sum X w p hh hx, RealJData.arthurFaceDensity, descend_mk]
    have ht : leviRoots R ∅ = R := by simp [leviRoots]
    simp only [RealJData.arthurFaceWeight, ht, Finset.empty_union]

private lemma modified (hh : HeightFamilyStatement X) (hx : X.IsHeightCompatible)
    (H : a) (hint : ∀ L : leviSpaces R a,
      Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν)
    (hface : ∀ Q : faces R a,
      Integrable (X.arthurFaceDensity w p f.val H Q) ((X.measures p).orbit dg dh).ν)
    (k : Finset E → ℂ)
    (hk : ∀ g, (∑ L ∈ leviSpaces R a, leviCorrection R a L ((X.correction p).mwFamily H) *
        familyZeroValue R L (inducedFamily R L a (X.heightFamilyAt g))) =
      ∑ Q ∈ faces R a, k Q * X.arthurFaceWeight p H Q g) :
    X.mwSum w p dg dh f H =
      ∑ Q : faces R a, k Q.val * X.arthurFaceIntegral w p dg dh f Q H := by
  unfold RealJData.mwSum RealJData.perturbationSum RealJData.perturbedJ
    RealJData.arthurFaceIntegral
  rw [integrate hint, integrate hface]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    dsimp only
    rw [density_sum X w p hh hx, hk g, ← Finset.sum_attach (faces R a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [RealJData.arthurFaceDensity, descend_mk, mul_left_comm]

set_option maxHeartbeats 600000 in
private theorem transfer (hh : HeightFamilyStatement X) : FaceComparisonStatement X w p dg dh f := by
  unfold FaceComparisonStatement
  intro C T I hx hline hg hr hi hint Q₀ F d c r
  obtain ⟨hprime, hprod⟩ := modifiedProduct C X.A.roots X.A.flat hline hg hr hi
  have hsum : ∀ᶠ H in regularApproach R a, X.arthurSum w p dg dh f H = F Q₀ H ∧
      X.mwSum w p dg dh f H = ∑ Q : faces R a, comparisonPrime R a (c H) Q.val * F Q H := by
    filter_upwards [hint] with H hH
    exact ⟨original X w p dg dh f hh hx H hH.1 Q₀.property,
      modified X w p dg dh f hh hx H hH.1 hH.2 (comparisonPrime R a (c H))
        (fun g => hprod H _ (hh hx g).1)⟩
  refine ⟨hsum, ?_⟩
  intro J hj z
  have : (regularApproach R a).NeBot := (realCorrectionComparison C hg hr hi).2.2.2.2.1
  have ho : Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (J Q₀)) :=
    (hj Q₀).congr' (hsum.mono fun _ h => h.1.symm)
  have hm : Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 z) := by
    refine Tendsto.congr' (hsum.mono fun _ h => h.2.symm) ?_
    exact tendsto_finsetSum _ fun Q _ => ((hprime Q.val Q.property).2.2).mul (hj Q)
  exact ⟨ho, ho.limUnder_eq, hm, hm.limUnder_eq⟩

end FaceSum

theorem faceComparison
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E] [BorelSpace E]
    [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure]
    [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    FaceComparisonStatement X w p dg dh f :=
  FaceSum.transfer X w p dg dh f (heightFamilyZeroValue X)

end Langlands.Stabilization.Local.WeightedReal
