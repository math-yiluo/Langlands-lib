import Langlands.Stabilization.Local.WeightedReal.ElementLaws

/-! # Equisingular limits of the real perturbation sums

At an element of the real Levi space whose neutral centralizer in `G̃` is
that of the Levi space (`Equisingular`), Arthur's perturbation sum
(MW II.1.2(2)) and the modified sum (MW II.1.5(1)) both reduce to their term
for the Levi space itself, take the value `equisingularJ` at zero, and, under
a uniform bound on the weighted orbit measures of the perturbed points,
converge absolutely to `equisingularJ` along the regular approach. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

/-- **Uniform local finiteness of the perturbed weighted orbit measures.**
For every compact set `K` of `G(ℝ)` there is one nonnegative `ν`-integrable
function `F` on the quotient `G_p \ G(ℝ)` such that, for all heights `H` of
the regular approach close to `0`, every `L` in `leviSpaces R a` (the spaces
`𝔞_L ⊆ 𝔞_M` of the Levi subgroups `L ⊇ M`) and every `x`
carrying the perturbed point `exp(H) p` into `K`, the weighted orbit density
`|ω(x)| |v_L(x)|` is at most `F` at the coset of `x`. -/
def PerturbedOrbitDomination [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E]
    [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (ν : Measure (LeftQuotient (D.stabilizer (X.C p)))) : Prop :=
  ∀ K : Set (rationalPoints G), IsCompact K →
    ∃ F : LeftQuotient (D.stabilizer (X.C p)) → ℝ, (∀ q, 0 ≤ F q) ∧ Integrable F ν ∧
      ∀ᶠ H in regularApproach R a, ∀ (L : leviSpaces R a) (x : rationalPoints G),
        (rationalTwist θ).conj x (D.point (X.exp H * p)) ∈ K →
          ‖(w x : ℂ)‖ * |X.weight L x| ≤ F (leftQuotientMap _ x)

/-- **The equisingular case of the real perturbation formulas** (MW II.1.2,
II.1.5, in the real setting of V.1.3).

Let `p` be equisingular (`he`), and assume that no root of the correction
data restricts to a nonzero form on the real split centre of the Levi
centralizer: `(X.correction p).realRoots = ∅`. Then for all Haar measures `dg`, `dh` and
every test `f`:

1. the modified and Arthur's perturbation sums coincide, and equal the term
   `perturbedJ H L` of the Levi space `L = a` for every `H`;
2. their value at `H = 0` is `equisingularJ`.

If moreover `ω` is continuous, the weights `v_L` are measurable on the
quotient, the discriminant `D(exp(H) p)^{1/2}` tends to `D(p)^{1/2}` along the
regular approach, and `PerturbedOrbitDomination` holds for the quotient
measure of `dg` and `dh`, then for every test `f`:

3. the densities of all terms of the sums are integrable for `H` close to `0`
   in the regular approach, and so is the equisingular density at `p`;
4. both sums tend to `equisingularJ`, so `arthurJ` and `weightedJ` equal
   `equisingularJ`. -/
def EquisingularLimitStatement [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (he : Equisingular D (X.C p)) : Prop :=
  (X.correction p).realRoots = ∅ →
  (∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
      [dg.IsHaarMeasure] [dh.IsHaarMeasure]
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    X.mwSum w p dg dh f = X.arthurSum w p dg dh f ∧
    (∃ L : leviSpaces R a, L.val = a ∧
      ∀ H, X.mwSum w p dg dh f H = X.perturbedJ w p dg dh f H L) ∧
    X.mwSum w p dg dh f 0 =
      equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f) ∧
  (Continuous (fun x => (w x : ℂ)) →
    (∀ L, Measurable (X.quotientWeight p L)) →
    Tendsto (fun H => realDiscriminantRoot θ (D.point (X.exp H * p))) (regularApproach R a)
      (𝓝 (realDiscriminantRoot θ (D.point p))) →
    ∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
      [dg.IsHaarMeasure] [dh.IsHaarMeasure],
      PerturbedOrbitDomination X w p ((X.measures p).orbit dg dh).ν →
      ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
        let ν := ((X.measures p).orbit dg dh).ν
        let J := equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f
        (∀ᶠ H in regularApproach R a, ∀ L : leviSpaces R a,
          Integrable (X.density w p f.val H L) ν) ∧
        Integrable (equisingularDensity X.A volume (X.C p) w f.val) ν ∧
        Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 J) ∧
        Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 J) ∧
        arthurJ X w p dg dh f = J ∧ weightedJ X w p dg dh f = J)

#check @EquisingularLimitStatement
#check @PerturbedOrbitDomination

end Langlands.Stabilization.Local.WeightedReal
