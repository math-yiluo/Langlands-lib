import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Curve compactifications for the elementary fibration argument -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Langlands.AlgebraicGeometry.PointTopology (openOver)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The compactification data of an elementary fibration used in the Artin argument.
The proper smooth compactification has geometrically irreducible curve fibres and
its boundary is finite étale and surjective over the base. -/
def HasRelativeCurveCompactification {X S : Scheme} (f : X ⟶ S) : Prop :=
  ∃ (P D : Scheme) (j : X ⟶ P) (i : D ⟶ P) (p : P ⟶ S),
    IsOpenImmersion j ∧ IsClosedImmersion i ∧ j ≫ p = f ∧
      range j = (range i)ᶜ ∧ SmoothOfRelativeDimension 1 p ∧ IsProper p ∧
      GeometricallyIrreducible p ∧ IsFinite (i ≫ p) ∧ Etale (i ≫ p) ∧ Surjective (i ≫ p)

/-- The compactification data are stable under base change. -/
theorem HasRelativeCurveCompactification.baseChange {X S S' : Scheme}
    {f : X ⟶ S} (h : HasRelativeCurveCompactification f) (g : S' ⟶ S) :
    HasRelativeCurveCompactification (pullback.snd f g) := by
  obtain ⟨P, D, j, i, p, hj, hi, hfp, hcompl, hsm, hpr, hirr, hfin, het, hsurj⟩ := h
  let j' := pullback.map f g p g j (𝟙 S') (𝟙 S) (by simpa using hfp.symm) (by simp)
  let i' := pullback.map (i ≫ p) g p g i (𝟙 S') (𝟙 S) (by simp) (by simp)
  have hj' : j' ≫ pullback.snd p g = pullback.snd f g := by simp [j']
  have hi' : i' ≫ pullback.snd p g = pullback.snd (i ≫ p) g := by simp [i']
  have hp := (IsPullback.of_hasPullback p g).flip
  have hjpb : IsPullback j' (pullback.fst f g) (pullback.fst p g) j := by
    apply IsPullback.of_right _ (by simp [j']) hp
    rw [hj', hfp]
    exact (IsPullback.of_hasPullback f g).flip
  have hipb : IsPullback i' (pullback.fst (i ≫ p) g) (pullback.fst p g) i := by
    apply IsPullback.of_right _ (by simp [i']) hp
    rw [hi']
    exact (IsPullback.of_hasPullback (i ≫ p) g).flip
  refine ⟨pullback p g, pullback (i ≫ p) g, j', i', pullback.snd p g,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hjpb.flip hj,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hipb.flip hi,
    hj', ?_, MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hp.flip hsm,
    MorphismProperty.of_isPullback (P := @IsProper) hp.flip hpr,
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hp.flip hirr,
    ?_, ?_, ?_⟩
  · simp [j', i', Scheme.Pullback.range_map, hcompl]
  · rw [hi']
    exact MorphismProperty.of_isPullback (P := @IsFinite)
      (IsPullback.of_hasPullback (i ≫ p) g) hfin
  · rw [hi']
    exact MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback (i ≫ p) g) het
  · rw [hi']
    exact MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback (i ≫ p) g) hsurj

/-- A pointed Zariski neighborhood of a smooth affine complex scheme of positive
relative dimension admits an elementary fibration over an affine base of
relative dimension one less. -/
def ArtinElementaryFibrationNeighborhoodStatement : Prop :=
  ∀ (n : ℕ) (X : Over (Spec (.of ℂ))) [SmoothOfRelativeDimension (n + 1) X.hom]
    [IsAffine X.left] (x : complexPoints X),
    ∃ (U : X.left.Opens) (S : Over (Spec (.of ℂ))) (f : openOver ℂ X U ⟶ S),
      x.left (IsLocalRing.closedPoint ℂ) ∈ U ∧ IsAffine S.left ∧
      SmoothOfRelativeDimension n S.hom ∧ HasRelativeCurveCompactification f.left

end Langlands.Cohomology.ArtinComparison
