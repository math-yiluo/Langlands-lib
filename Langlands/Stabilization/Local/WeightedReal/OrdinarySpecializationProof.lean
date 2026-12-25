import Langlands.Stabilization.Local.WeightedReal.OrdinarySpecialization

/-! # Proof of the ordinary specialization -/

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

/-- The map of real points induced by the identity automorphism is the identity. -/
lemma rationalPoints_mapEquiv_refl :
    rationalPoints.mapEquiv (Iso.refl G) = MulEquiv.refl (rationalPoints G) := by
  refine MulEquiv.ext fun x => ?_
  change x ≫ (𝟙 G : G ⟶ G).hom.hom = x
  simp only [Grp.id_hom_hom, Category.comp_id]

/-- For the identity automorphism the twisted space is the ordinary one. -/
lemma rationalTwist_refl :
    rationalTwist (Iso.refl G) = TwistedSpace.ordinary (rationalPoints G) := by
  rw [rationalTwist, rationalPoints_mapEquiv_refl]
  rfl

/-- For the identity automorphism, twisted conjugation is ordinary
conjugation `x⁻¹ y x`. -/
lemma rationalTwist_refl_conj (x y : rationalPoints G) :
    (rationalTwist (Iso.refl G)).conj x y = x⁻¹ * y * x := by
  rw [rationalTwist_refl]
  rfl

/-- For the identity automorphism the twisted discriminant is the ordinary one. -/
lemma realDiscriminantRoot_refl [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    realDiscriminantRoot (Iso.refl G) = ordinaryDiscriminantRoot (G := G) := by
  funext y
  simp only [realDiscriminantRoot, ordinaryDiscriminantRoot, ordinaryAdjoint,
    adjointDifferential, adjointAt, Iso.refl_trans]

/-- With the identity automorphism and the trivial character, the twisted
orbit function is the ordinary one. -/
lemma weightedOrbit_refl_one (y : rationalPoints G) {H : Subgroup (rationalPoints G)}
    (h : H ≤ (rationalTwist (Iso.refl G)).centralizer y) (f : rationalPoints G → ℂ) :
    weightedOrbit (rationalTwist (Iso.refl G)) y h 1 f =
      ordinaryOrbit y (h.trans (rationalTwist_refl_centralizer_le y)) f := by
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    unfold weightedOrbit
    split_ifs with hω
    · change ((1 : rationalPoints G →* ℂˣ) x : ℂ) * f ((rationalTwist (Iso.refl G)).conj x y) =
        f (x⁻¹ * y * x)
      rw [rationalTwist_refl_conj, MonoidHom.one_apply, Units.val_one, one_mul]
    · exact absurd (fun z _ => by simp) hω

end Ordinary

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {τ : M ≅ M}
  {D : LeviChart (Iso.refl G) τ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]

/-- With the identity automorphism and the trivial character, each term of
the perturbation sum is the ordinary term `X.ordinaryTerm`. -/
lemma RealJData.perturbedJ_refl_one [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)] (X : RealJData D R a)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (H : a) (L : leviSpaces R a) :
    X.perturbedJ 1 p dg dh f H L = X.ordinaryTerm p dg dh f H L := by
  unfold RealJData.perturbedJ RealJData.ordinaryTerm RealJData.density
  rw [realDiscriminantRoot_refl]
  congr 1
  congr 1
  funext q
  rw [weightedOrbit_refl_one]

/-- The ordinary specialization of the real weighted orbital integrals. -/
theorem ordinarySpecialization : OrdinarySpecializationStatement := by
  intro G M _ _ _ _ τ D E _ _ _ _ _ R a V _ _ _ dg _ f
  refine ⟨rationalTwist_refl, realDiscriminantRoot_refl, fun X p dh _ => ⟨?_, ?_⟩, ?_⟩
  · unfold weightedJ RealJData.mwSum RealJData.perturbationSum
    congr 1
    funext H
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [RealJData.perturbedJ_refl_one]
  · unfold arthurJ RealJData.arthurSum RealJData.perturbationSum
    congr 1
    funext H
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [RealJData.perturbedJ_refl_one]
  · intro p C h A dV _ m
    unfold equisingularJ equisingularDensity
    rw [realDiscriminantRoot_refl]
    congr 1
    congr 1
    funext q
    rw [weightedOrbit_refl_one]

end Langlands.Stabilization.Local.WeightedReal
