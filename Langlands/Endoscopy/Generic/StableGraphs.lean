import Langlands.Endoscopy.LieKernel.Analysis

/-! # Stable conjugacy between fixed rational Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Stable conjugacy on fixed regular Cartans is represented by a finite
family of measured linear equivalences acting freely on regular vectors. -/
def StableGraphsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (K : Type u) [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), P.IsKernel →
    ∀ {x y : Space G}, Regular G x → Regular G y →
    ∃ (n : ℕ) (e : Fin n → Cartan G x ≃ₗ[F] Cartan G y),
      (∀ i, MeasurePreserving (e i) (P.dZ x) (P.dZ y) ∧
        ∃ g : GeometricLie.Points K G, ∀ u, adjoint G K g (GeometricLie.extend K G u.val).val =
          (GeometricLie.extend K G (e i u).val).val) ∧
      ∀ v : Cartan G x, Regular G v.val →
        Function.Injective (fun i => e i v) ∧
        ∀ w : Cartan G y, w.val ∈ LieKernel.stable G K v.val ↔ ∃ i, e i v = w

end Langlands.Endoscopy.Generic
