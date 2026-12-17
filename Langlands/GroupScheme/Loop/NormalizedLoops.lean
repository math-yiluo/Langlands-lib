import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.IntegralModel.NormalizedWeil
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Geometric loops and the comparison with the normalized model -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Loop

open CommutativeAlgebra.NormalizedCover IntegralModel
open Langlands.AlgebraicGeometry.PointTopology

section

variable {K : Type u} [Field K]
local notation "A" => CommAlgCat.of (CommRingCat.of K) K
local notation "F" => CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)

/-- The Laurent series test over the base disc agrees with the punctured disc
of the ground field, by the identity on the underlying spectrum. -/
def genericTestIso :
    (algSpec (CommRingCat.of (PowerSeries K))).obj (op F) ≅ puncturedSpec A := by
  refine Over.isoMk (Iso.refl _) ?_
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom
    ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.map (algebraMap K K)))) =
    Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  have h : PowerSeries.map (algebraMap K K) = RingHom.id (PowerSeries K) := by
    ext f n
    rfl
  rw [Category.id_comp, h, RingHom.comp_id]

/-- Evaluate a geometric loop as a point with Laurent series coefficients. -/
def loopCoefficients (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) :
    (loop G).obj A ≃* G.affinePoints F :=
  (G.points.mapIso (genericTestIso (K := K)).op).groupIsoToMulEquiv

/-- Apply a comparison to the fixed Weil functor to a geometric loop. -/
def weilLoop {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C] [AddCommGroup X]
    {W : Type v} [Group W] {ρ : W →* (C →ₐ[PowerSeries K] C)} {τ : W →* (X ≃ₗ[ℤ] X)}
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ) :
    (loop G).obj A →* FixedWeil.points ρ τ F :=
  (j.app F).hom.comp (loopCoefficients G).toMonoidHom

end

/-- The generic comparison is bijective on loops. It takes sections to the
restriction of their characters, and intertwines the normalized comparison
on loops with pullback on character values. -/
def NormalizedLoopsStatement : Prop :=
  ∀ {K C X : Type u} [Field K] [CommRing C] [Algebra (PowerSeries K) C]
    [Module.Finite (PowerSeries K) C] [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine G.X.left]
    (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ),
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j) →
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let r := CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K))
    Function.Bijective (weilLoop j) ∧
    (∀ x, weilLoop j (sectionLoop G x) =
      FixedWeil.map ρ τ r (j.app O (rationalPointEquiv (PowerSeries K) G.X x))) ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine H.X.left]
      (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ),
    let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    let σ := action (LaurentSeries K) ρ
    let pull := FixedWeil.coverMapHom ρ σ τ (pullback (PowerSeries K) (LaurentSeries K) C)
      (action_pullback (LaurentSeries K) ρ) F
    ∀ x y, targetLoop f x = sectionLoop H y ↔
      FixedWeil.map σ τ r (d.hom.app O (rationalPointEquiv (PowerSeries K) H.X y)) =
        pull (weilLoop j x)

end Langlands.GroupScheme.Loop
