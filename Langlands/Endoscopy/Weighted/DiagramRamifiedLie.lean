import Langlands.Endoscopy.Weighted.DiagramAdjointFace
import Langlands.Endoscopy.Weighted.DiagramLieAmbient
import Langlands.Endoscopy.Weighted.LiePinnedUnramified

/-! # The ramified transformation in the adjoint torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe a b i j k

/-- One nontrivial character for the whole Lie factor and the resulting
    cancellation criterion for the weighted row. -/
def HasRamifiedLieTransformation {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M N : DiagramPinned F K} (V : LiePinnedCover M N) (H₀ : LocalFieldIntegralModel F N.group)
    (X : Space M.group) (A : Set (Space M.group)) (d : Space M.group → ℂ) : Prop :=
  ∃ χ : N.integralPoints H₀ →* ℂˣ, χ ≠ 1 ∧
    (∀ (g : N.integralPoints H₀) Y, ∃! Y', g.val • V.differential Y = V.differential Y') ∧
    (∀ (g : N.integralPoints H₀) Y Y', g.val • V.differential Y = V.differential Y' →
      d Y' = (χ g : ℂ) * d Y ∧ d Y = (χ g : ℂ)⁻¹ * d Y') ∧
    (X ∈ A → ∀ (W : LieSumData.{0,a,b,i,j,k} F) (meas : W.Measures) (f : W.L → Space M.group) (a : ℂ),
      LieOrbitRepresentatives (rationalPoints M.group) A (fun r => f (W.point r)) →
      ∀ g : N.integralPoints H₀, χ g ≠ 1 →
      (∀ r s, g.val • V.differential (f (W.point r)) ∈
        MulAction.orbit V.rationalImage (V.differential (f (W.point s))) →
        Nonempty (W.TermTransport meas r s)) →
      (LieDescentRow.mk W meas (fun r => d (f (W.point r))) a).Cancels)

/-- Ramified barred action gives a nontrivial multiplier on the compact
    adjoint torus, uniformly in the matching diagram above an unramified field. -/
def DiagramRamifiedLieStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
  letI := localNormedField F
  letI := localNormedField_ultrametric F
  letI := localNormedField_complete F
  let K := SeparableClosure F
  ∀ (P M N : DiagramPinned F K) (ν : P.datum.Y) (D₀ : DiagramStandardFace P M ν)
    (A₀ : DiagramAdjointMap P N) (hc : N.RationalChamber),
    (∀ i ∈ P.datum.simple, 0 ≤ P.datum.datum.root' i ν) →
    ∀ (H₀ : LocalFieldIntegralModel F N.group), LiePinnedModel N H₀ →
    ∃ E : FiniteGaloisIntermediateField F K, E.toIntermediateField ≤ inertiaFixedField F ∧
    ∀ (L : IntermediateField F K) [FiniteDimensional F L] [IsGalois F L],
    E.toIntermediateField ≤ L →
    letI := LocalField.canonicalNormedField F L
    letI := LocalField.canonicalNormedAlgebra F L
    letI : IsUltrametricDist L :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (isNonarchimedean_spectralNorm (K := F) (L := L))
    letI : ProperSpace L := FiniteDimensional.proper F L
    ∀ (H : DiagramPinned F K) (D D' A B G : BasedDatum.{0,0,0})
      (T : DiagramTorusMaps D D' M.datum A B) (P₀ : DiagramRootTable T)
      (C : DiagramAmbient P₀ H.datum G) (S : CommGroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom S.toGrp.X.hom] (R : DiagramRootChart C L S) (m : DiagramTorusMatch R)
      (c : DiagramRootCover C) (U : LieTorusTwist M.datum (L ≃ₐ[F] L))
      (q : DiagramTransferRoots R) (h : DiagramFolding C) (J : DiagramLieGalois R U q.s)
      (X : Space M.group) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
      (Z : LiePinnedSplitting M U X T₀),
      HasDiagramFirstRoots C (R.point m.ε) q.s →
      (∀ σ : Gal(K/F), J.b (σ.restrictNormal L) = (pinningStar H.pin σ).val) →
      (∃ σ ∈ separableInertia F, (pinningStar H.pin σ).val ≠ 1) →
      let d := m.pinnedOrbit c q h J Z
      HasRamifiedLieTransformation.{a,b,i,j,k} (A₀.cover D₀ hc) H₀ X
        (stableToralClass M.pin m.coverPoint)
        d.rationalFactor

end Langlands.Endoscopy.Weighted
