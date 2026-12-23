import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral
import Langlands.Endoscopy.TwistedSpaceExamples

/-! # The ordinary specialization of the real weighted orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.LinearAlgebra Langlands.Stabilization.Local.Weighted
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Ordinary

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))}

/-- The adjoint action `Ad(y)` of a real point: the differential at the
identity of the inner automorphism `x ↦ y x y⁻¹`. -/
def ordinaryAdjoint [IsAffineHom G.X.hom] (y : rationalPoints G) :
    Module.End ℝ (Additive (lieKernel G ℝ)) :=
  Lie.targetMapLinear (G.innerIso y).hom ℝ

/-- The ordinary discriminant factor `|D^G(y)|^{1/2}`: the positive square
root of the absolute value of `det(1 - Ad(y)_s)` on the quotient of the Lie
algebra by the kernel of `1 - Ad(y)_s`, where `Ad(y)_s` is the semisimple
part of `Ad(y)`. -/
def ordinaryDiscriminantRoot [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (y : rationalPoints G) : ℝ :=
  Real.sqrt |movingDet (jordanSemisimplePart (ordinaryAdjoint y))|

/-- The ordinary orbit function `H x ↦ f(x⁻¹ y x)` on `H \ G(ℝ)`, for a
subgroup `H` of the centralizer of `y`. -/
def ordinaryOrbit (y : rationalPoints G) {H : Subgroup (rationalPoints G)}
    (h : H ≤ Subgroup.centralizer {y}) (f : rationalPoints G → ℂ) : LeftQuotient H → ℂ :=
  descend H (fun x => f (x⁻¹ * y * x)) (by
    intro c x
    have hc : y * c.val = c.val * y := Subgroup.mem_centralizer_iff.mp (h c.property) y rfl
    have he : (c.val * x)⁻¹ * y * (c.val * x) = x⁻¹ * y * x := by
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc y, hc, ← mul_assoc c.val⁻¹,
        ← mul_assoc c.val⁻¹, inv_mul_cancel, one_mul, mul_assoc]
    rw [he])

/-- For the identity automorphism, the twisted centralizer of `y` lies in
the ordinary centralizer of `y`. -/
lemma rationalTwist_refl_centralizer_le (y : rationalPoints G) :
    (rationalTwist (Iso.refl G)).centralizer y ≤ Subgroup.centralizer {y} := by
  intro x hx
  have hx' : x⁻¹ * y * x = y := by
    have h : (rationalTwist (Iso.refl G)).conj x y = y := hx
    simpa [rationalTwist, TwistedSpace.conj, TwistedSpace.ofAut, rationalPoints.mapEquiv,
      rationalPoints.map_apply] using h
  rw [Subgroup.mem_centralizer_iff]
  intro m hm
  rw [Set.mem_singleton_iff.mp hm]
  calc y * x = x * (x⁻¹ * y * x) := by group
    _ = x * y := by rw [hx']

end Ordinary

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {τ : M ≅ M}
  {D : LeviChart (Iso.refl G) τ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The common subgroup of the perturbed formula lies in the ordinary
centralizer of every perturbed point. -/
lemma RealJData.ordinary_le (X : RealJData D R a) (p : rationalPoints M) (H : a) :
    D.stabilizer (X.C p) ≤ Subgroup.centralizer {D.point (X.exp H * p)} :=
  (X.perturbation_le p H).trans (rationalTwist_refl_centralizer_le _)

variable [MeasurableSpace E] [BorelSpace E]

/-- The term of the perturbation sum indexed by `L`, written with ordinary
conjugation, the ordinary discriminant and trivial `ω`:
`|D^G(γ_H)|^{1/2} ∫ f(x⁻¹ γ_H x) v_L(x) dν(x)` with `γ_H = D.point (exp H · p)`. -/
def RealJData.ordinaryTerm [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)] (X : RealJData D R a)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (H : a) (L : leviSpaces R a) : ℂ :=
  (ordinaryDiscriminantRoot (D.point (X.exp H * p)) : ℂ) *
    ∫ q, ordinaryOrbit (D.point (X.exp H * p)) (X.ordinary_le p H) f.val q *
      (X.quotientWeight p L q : ℂ) ∂((X.measures p).orbit dg dh).ν

/-- The ordinary specialization (`θ = 1`, `ω = 1`) of the real weighted
orbital integrals: the twisted space is the ordinary one, the twisted
discriminant is the ordinary one, and `weightedJ`, `arthurJ` and the
equisingular integral are the corresponding limits and integrals of
`f(x⁻¹ γ x)`, with the MW and the Arthur correction factors respectively. -/
def OrdinarySpecializationStatement : Prop :=
  ∀ (G M : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] [IsAffine M.X.left]
    (τ : M ≅ M) (D : LeviChart (Iso.refl G) τ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (R : Finset E) (a : Submodule ℝ E)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    rationalTwist (Iso.refl G) = TwistedSpace.ordinary (rationalPoints G) ∧
    realDiscriminantRoot (Iso.refl G) = ordinaryDiscriminantRoot (G := G) ∧
    (∀ (X : RealJData D R a) (p : rationalPoints M) (dh : Measure (X.neutral p))
        [dh.IsHaarMeasure],
      weightedJ X 1 p dg dh f = limUnder (regularApproach R a) (fun H =>
          ∑ L : leviSpaces R a, leviCorrection R a L.val ((X.correction p).mwFamily H) *
            X.ordinaryTerm p dg dh f H L) ∧
      arthurJ X 1 p dg dh f = limUnder (regularApproach R a) (fun H =>
          ∑ L : leviSpaces R a, leviCorrection R a L.val ((X.correction p).arthurFamily H) *
            X.ordinaryTerm p dg dh f H L)) ∧
    ∀ (p : rationalPoints M) (C : RealCentralizer τ p) (h : Equisingular D C)
      (A : RealParabolicHeights D R a) (dV : Measure (relativeSpace R a)) [dV.IsAddHaarMeasure]
      (m : OrbitMeasure dg (D.stabilizer C)),
      equisingularJ A dV C h m 1 f = (ordinaryDiscriminantRoot (D.point p) : ℂ) *
        ∫ q, ordinaryOrbit (D.point p)
            ((D.stabilizer_le C).trans (rationalTwist_refl_centralizer_le _)) f.val q *
          (A.orbitWeight dV C q : ℂ) ∂m.ν

end Langlands.Stabilization.Local.WeightedReal
