import Langlands.Stabilization.Local.WeightedReal.OrbitalHeight
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotientProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement

/-! # The common height multiplier before and after perturbation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem orbit_scalar {G Y : Type*} [Group G] (B : TwistedSpace G Y) (p : Y)
    {N : Subgroup G} (i : N ≤ B.centralizer p) (w : G →* ℂˣ)
    (f g : Y → ℂ) (c : ℂ) (hg : ∀ x, g (B.conj x p) = c * f (B.conj x p))
    (q : LeftQuotient N) :
    weightedOrbit B p i w g q = c * weightedOrbit B p i w f q := by
  unfold weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | h x =>
      change (w x : ℂ) * g (B.conj x p) = c * ((w x : ℂ) * f (B.conj x p))
      rw [hg, mul_left_comm]
  · simp

section Height

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {n : ℕ}
  (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
  (v : Fin n → ℝ)

theorem continuous_realHeight [IsAffine G.X.left] : Continuous (realHeight χ v) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun x => (rationalCharacterEval (χ i).val x : ℝ)) :=
    Units.continuous_val.comp (continuous_rationalCharacterEval G (χ i).val)
  exact continuous_const.add (hc.abs.log (fun x => abs_ne_zero.mpr (Units.ne_zero _)))

end Height

set_option maxHeartbeats 1000000 in
theorem orbitalHeight
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
    (v : Fin n → ℝ) : OrbitalHeightStatement V X w χ v := by
  classical
  unfold OrbitalHeightStatement
  intro H
  refine ⟨continuous_realHeight χ v, realHeight_conj χ v, ?_⟩
  intro p b hb
  constructor
  · intro i ν f O
    have hm (x : rationalPoints M) :
        b (H (D.point ((rationalTwist τ).conj x p))) * f ((rationalTwist τ).conj x p) =
        b (H (D.point p)) * f ((rationalTwist τ).conj x p) := by
      rw [D.point_conj, show H ((rationalTwist θ).conj (rationalPoints.map D.j x) (D.point p)) =
        H (D.point p) from realHeight_conj χ v _ _]
    unfold O
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact orbit_scalar _ p i _ f (fun y => b (H (D.point y)) * f y) _ hm q
  intro dg dh _ _ f g hg
  have hm (u : rationalPoints G) (x : rationalPoints G) :
      g.val ((rationalTwist θ).conj x u) = b (H u) * f.val ((rationalTwist θ).conj x u) := by
    rw [hg, show H ((rationalTwist θ).conj x u) = H u from realHeight_conj χ v x u]
  constructor
  · intro e m
    have hs (q : LeftQuotient (D.stabilizer (X.C p))) :
        equisingularDensity X.A volume (X.C p) w g.val q =
          b (H (D.point p)) * equisingularDensity X.A volume (X.C p) w f.val q := by
      unfold equisingularDensity
      rw [orbit_scalar _ _ _ _ _ _ _ (hm _) q, mul_assoc]
    unfold equisingularJ
    simp_rw [hs]
    rw [integral_const_mul, mul_left_comm]
  let k := fun u : a => b (H (D.point (X.exp u * p)))
  have hs (r : a → Finset E → StrongDual ℝ a → ℂ) (u : a) :
      X.perturbationSum w p dg dh g r u = k u * X.perturbationSum w p dg dh f r u := by
    simp only [RealJData.perturbationSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hd (q : LeftQuotient (D.stabilizer (X.C p))) :
        X.density w p g.val u L q = k u * X.density w p f.val u L q := by
      unfold RealJData.density
      rw [orbit_scalar _ _ _ _ _ _ _ (hm _) q, mul_assoc]
    unfold RealJData.perturbedJ
    simp_rw [hd]
    rw [integral_const_mul]
    ring
  have hc : Continuous (rationalPoints.map D.j) :=
    continuous_rationalPointMap ℝ D.j.hom.hom
  have hk : Tendsto k (regularApproach R a) (𝓝 (b (H (D.point p)))) := by
    have hk' : Continuous k := by
      simp only [k, LeviChart.point, map_mul]
      exact hb.comp ((continuous_realHeight χ v).comp
        (((hc.comp X.continuous_exp).mul continuous_const).mul continuous_const))
    have hz : k 0 = b (H (D.point p)) := by simp only [k, X.exp_zero, one_mul]
    exact hz ▸ (hk'.tendsto 0).mono_left nhdsWithin_le_nhds
  have : (regularApproach R a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (dense_inner_ne_zero ((restrictedRoots a R).erase 0) (Finset.notMem_erase _ _) 0)
  refine ⟨hs, fun hf => ?_, fun hf => ?_⟩
  · exact ((hk.mul hf).congr' (Eventually.of_forall fun u =>
      (hs (X.correction p).arthurFamily u).symm)).limUnder_eq
  · exact ((hk.mul hf).congr' (Eventually.of_forall fun u =>
      (hs (X.correction p).mwFamily u).symm)).limUnder_eq

end Langlands.Stabilization.Local.WeightedReal
