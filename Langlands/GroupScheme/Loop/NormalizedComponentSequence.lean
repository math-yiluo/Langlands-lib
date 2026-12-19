import Langlands.GroupScheme.Loop.PicardComponentSequence
import Langlands.GroupScheme.IntegralModel.NormalizedWeil

/-! # Component groups from normalization of the cover -/

noncomputable section
universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IntegralModel CommutativeAlgebra.NormalizedCover
open scoped HenselianComponents

/-- The component sequence for the map to a normalized finite type Néron model,
using its given presentation and generic identification. -/
def HasNormalizedComponents {K : Type u} [Field K] [IsAlgClosed K]
    (ht : TwistedTorsorStatement.{u})
    {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j))
    {Λ : Type w} [Group Λ] (v : (loop (k := CommRingCat.of K) G.toGrp).obj (CommAlgCat.of K K) →* Λ) :
    Prop :=
  let T := (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G.toGrp
  haveI : IsAffine T.X.left := by
    change IsAffine (Limits.pullback G.toGrp.X.hom (Spec.algebraMap (PowerSeries K) (LaurentSeries K)))
    infer_instance
  haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  ConnectedSpace T.X.left ∧ Function.Surjective v ∧
  ∃ (hg : Function.Bijective (generic (PowerSeries K) (LaurentSeries K) C))
    (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (_ : IsAffine H.toGrp.X.left) (_ : Smooth H.toGrp.X.hom)
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ),
    let M := normalizedModel (LaurentSeries K) ρ τ j d hg hj
    let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    M.IsFiniteTypeNeron ∧ M.HasGreatestBoundedPoints ∧
      (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f ≫ M.genericIso.hom = 𝟙 T ∧
      (∃ P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H.toGrp),
        P.FiniteType ∧ @DiscreteTopology _ P.geometricTopology) ∧
      HasPicardComponentSequence (K := K) ht f v

/-- On a generically free transitive cover the normalized reduction criterion
suffices for the component sequence. -/
def NormalizedComponentSequenceStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    [Module.Free (PowerSeries K) C]
    [Algebra.Etale (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C)]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W],
    IsUnit (Nat.card W : K) →
    ∀ (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
      {L : Type u} [Field L] [Algebra (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
      (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L),
      Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) = Nat.card W →
      Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)) →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
      (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
      (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j))
      {Λ : Type w} [Group Λ] (v : (loop (k := CommRingCat.of K) G.toGrp).obj (CommAlgCat.of K K) →* Λ),
    Function.Surjective v →
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    (∀ (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine H.X.left]
        [Smooth H.X.hom] [IsAffineHom H.X.hom]
        (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ),
      let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
      ∀ x, v x = 1 ↔ ∃ z, targetLoop f x = sectionLoop H z ∧ reductionComponent K H z = 1) →
    HasNormalizedComponents ht ρ τ G j hj v

end Langlands.GroupScheme.Loop
