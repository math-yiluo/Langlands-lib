import Langlands.Stabilization.Local.WeightedReal.RealCorrection

/-! # The real elementwise weighted orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A Levi containing the initial Levi with the same origin. -/
structure LargerLevi (D : LeviChart θ τ) (R : Finset E) (L : Submodule ℝ E) where
  group : GroupScheme (Spec (CommRingCat.of ℝ))
  twist : group ≅ group
  chart : LeviChart θ twist
  incl : M ⟶ group
  same : incl ≫ chart.j = D.j
  origin : chart.z = D.z
  intertwine : τ.hom ≫ incl = incl ≫ twist.hom
  A : RealParabolicHeights chart R L

/-- Place the centralizer Haar measure in the ambient group, and use a
Weil quotient measure for each pair of Haar measures. -/
structure RealOrbitMeasures (D : LeviChart θ τ) (C : RealCentralizer τ p) where
  e : neutralPoints C.i ≃ₜ* D.stabilizer C
  incl : ∀ x, (e x).val = rationalPoints.map D.j x.val
  closed : IsClosed (neutralPoints C.i : Set (rationalPoints M))
  orbit : ∀ (dg : Measure (rationalPoints G)) (dh : Measure (neutralPoints C.i))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure], OrbitMeasure dg (D.stabilizer C)
  transport : ∀ (dg : Measure (rationalPoints G)) (dh : Measure (neutralPoints C.i))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure], (orbit dg dh).dh = dh.map e

/-- Input coordinates for perturbing any element of the fixed real Levi space. -/
structure RealJData (D : LeviChart θ τ) (R : Finset E) (a : Submodule ℝ E) where
  A : RealParabolicHeights D R a
  larger : ∀ L : leviSpaces R a, LargerLevi D R L.val
  compact : ∀ L, (larger L).A.K = A.K
  exp : a → rationalPoints M
  continuous_exp : Continuous exp
  exp_zero : exp 0 = 1
  exp_add : ∀ H H', exp (H + H') = exp H * exp H'
  injective : Function.Injective exp
  central : ∀ H x, x * exp H = exp H * x
  fixed : ∀ H, rationalPoints.map τ.hom (exp H) = exp H
  height : ∀ H, A.project (logHeight (exp H)) = (relativeSpace R a).orthogonalProjectionOnto H.val
  C : ∀ p, RealCentralizer τ p
  measures : ∀ p, RealOrbitMeasures D (C p)
  correction : ∀ p, RealCorrection D p R a

namespace RealJData

variable (X : RealJData D R a)

/-- The neutral algebraic Levi centralizer on real points. -/
abbrev neutral (p : rationalPoints M) := neutralPoints (X.C p).i

/-- Perturbing by a central element commutes with twisted conjugation. -/
lemma conj_exp_mul (x p : rationalPoints M) (H : a) :
    (rationalTwist τ).conj x (X.exp H * p) = X.exp H * (rationalTwist τ).conj x p := by
  change x⁻¹ * (X.exp H * p) * rationalPoints.map τ.hom x =
    X.exp H * (x⁻¹ * p * rationalPoints.map τ.hom x)
  rw [← mul_assoc, X.central]
  simp only [mul_assoc]

/-- The original subgroup centralizes every perturbed point. -/
lemma perturbation_le (p : rationalPoints M) (H : a) :
    D.stabilizer (X.C p) ≤ (rationalTwist θ).centralizer (D.point (X.exp H * p)) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (rationalTwist τ).conj x p = p :=
    (schemeCentralizer M τ p (X.C p).Z (X.C p).i (X.C p).represents).2.1 hx
  change (rationalTwist θ).conj (rationalPoints.map D.j x) (D.point (X.exp H * p)) = _
  rw [← D.point_conj, X.conj_exp_mul, hx']

variable [MeasurableSpace E] [BorelSpace E]

/-- The volume for `L` on the group. For `L = a` use the initial coordinates. -/
def weight (L : leviSpaces R a) (g : rationalPoints G) : ℝ :=
  if L.val = a then
    Endoscopy.Weighted.arthurWeight volume (fun S => -X.A.height S g)
  else
    Endoscopy.Weighted.arthurWeight volume (fun S => -(X.larger L).A.height S g)

lemma weight_mul (L : leviSpaces R a) (x : rationalPoints M) (g : rationalPoints G) :
    X.weight L (rationalPoints.map D.j x * g) = X.weight L g := by
  unfold weight
  split
  · exact X.A.volume_mul volume x g
  · have h : rationalPoints.map D.j x = rationalPoints.map (X.larger L).chart.j
        (rationalPoints.map (X.larger L).incl x) := by
      rw [← (X.larger L).same, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
      rfl
    rw [h]
    exact (X.larger L).A.volume_mul volume _ g

/-- The weight for `L` on the fixed denominator of the singular formula. -/
def quotientWeight (p : rationalPoints M) (L : leviSpaces R a) :
    LeftQuotient (D.stabilizer (X.C p)) → ℝ :=
  descend _ (X.weight L) (by
    intro h g
    obtain ⟨x, _, hx⟩ := h.property
    rw [← hx, X.weight_mul])

/-- The integrand for the term indexed by `L`. -/
def density (w : rationalPoints G →* ℂˣ) (p : rationalPoints M) (f : rationalPoints G → ℂ)
    (H : a) (L : leviSpaces R a) (q : LeftQuotient (D.stabilizer (X.C p))) : ℂ :=
  weightedOrbit (rationalTwist θ) (D.point (X.exp H * p)) (X.perturbation_le p H) w f q *
    (X.quotientWeight p L q : ℂ)

variable [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)]
  (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
  (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure] [dh.IsHaarMeasure]
  (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

/-- The discriminant-normalized integral on the common quotient. -/
def perturbedJ (H : a) (L : leviSpaces R a) : ℂ :=
  (realDiscriminantRoot θ (D.point (X.exp H * p)) : ℂ) *
    ∫ q, X.density w p f.val H L q ∂((X.measures p).orbit dg dh).ν

/-- A finite sum over the Levi spaces, with the spectral value at zero
computed in each Levi. -/
def perturbationSum (r : a → Finset E → StrongDual ℝ a → ℂ) (H : a) : ℂ :=
  ∑ L : leviSpaces R a, leviCorrection R a L.val (r H) * X.perturbedJ w p dg dh f H L

/-- Arthur's perturbation sum, MW II.1.2(2). -/
def arthurSum : a → ℂ := X.perturbationSum w p dg dh f (X.correction p).arthurFamily

/-- The modified perturbation sum, MW II.1.5(1). -/
def mwSum : a → ℂ := X.perturbationSum w p dg dh f (X.correction p).mwFamily

end RealJData

/-- Approach zero through logarithms off all nonzero restricted root walls. -/
def regularApproach (R : Finset E) (a : Submodule ℝ E) : Filter a :=
  𝓝[regularHeights ((restrictedRoots a R).erase 0)] 0

variable (X : RealJData D R a) [MeasurableSpace E] [BorelSpace E]
  [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)]
  (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
  (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure] [dh.IsHaarMeasure]
  (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

/-- Arthur's original limit, evaluated when it exists. -/
def arthurJ : ℂ := limUnder (regularApproach R a) (X.arthurSum w p dg dh f)

/-- The modified elementwise weighted integral in MW V.1.3, evaluated when
the perturbation limit exists. -/
def weightedJ : ℂ := limUnder (regularApproach R a) (X.mwSum w p dg dh f)

#check weightedJ

end Langlands.Stabilization.Local.WeightedReal
