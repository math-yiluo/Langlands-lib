import Langlands.Endoscopy.LieKernel.Analysis

/-! # Stable transport of rational Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Agreement of two geometric conjugations at one regular vector implies
agreement on its Cartan. A geometric conjugation carrying one regular
rational vector to another descends to a measured rational linear equivalence. -/
def StableTransportStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsGalois F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), P.IsKernel →
    ∀ {x : Space G}, Regular G x → ∀ (v : Cartan G x), Regular G v.val →
    ∀ g : GeometricLie.Points K G,
      (∀ h : GeometricLie.Points K G,
        adjoint G K g (GeometricLie.extend K G v.val).val =
          adjoint G K h (GeometricLie.extend K G v.val).val →
        ∀ u : Cartan G x, adjoint G K g (GeometricLie.extend K G u.val).val =
          adjoint G K h (GeometricLie.extend K G u.val).val) ∧
      ∀ {y : Space G}, Regular G y → ∀ (w : Cartan G y), Regular G w.val →
        adjoint G K g (GeometricLie.extend K G v.val).val = (GeometricLie.extend K G w.val).val →
        ∃ e : Cartan G x ≃ₗ[F] Cartan G y, e v = w ∧ MeasurePreserving e (P.dZ x) (P.dZ y) ∧
          ∀ u, adjoint G K g (GeometricLie.extend K G u.val).val =
            (GeometricLie.extend K G (e u).val).val

end Langlands.Endoscopy.Generic
