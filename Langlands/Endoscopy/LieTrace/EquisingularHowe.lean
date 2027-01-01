import Langlands.Endoscopy.LieTrace.EquisingularConjugation
import Langlands.Endoscopy.LieTrace.RegularHowe

/-! # Equisingular weighted Howe finiteness -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory SimultaneousTransfer
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v w t

/-- For a system of parabolics closed under proper faces, the equisingular
integrals give distributions supported on orbit closures. Their restrictions
to tests with fixed open periods span a finite-dimensional space. -/
def EquisingularHoweStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : Type t} (R : Λ → Finset E)
    (G : Λ → GroupScheme (Spec (CommRingCat.of F)))
    [∀ j, IsAffineHom (G j).X.hom] [∀ j, LocallyOfFiniteType (G j).X.hom]
    (A : ∀ j, ArthurHeights (Iso.refl (G j)) (Iso.refl M) (R j) a),
    (∀ j, ((A j).parabolic (A j).base).z = 1) → (∀ j p, Nonempty ((A j).Jordan p)) →
    ∀ {I : Type v} (X : I → Space M) {dg : ∀ j, Ambient (G j)}
      (m : ∀ j i, OrbitMeasure (dg j).val (torus (G j) (leviPoint (A j) (X i)))),
    (∃ K : Set (Space M), IsCompact K ∧ ∀ i, ∃ y ∈ K, ∃ g : rationalPoints M, X i = g • y) →
    (∀ j i, StabilizerInLevi (A j) (leviPoint (A j) (X i))) →
    (∀ j (q : ProperFace (R j) a), ∃ (k : Λ)
      (C : LeviCoordinates (Iso.refl (G j)) (Iso.refl (G k))) (h : R k = leviRoots (R j) q.val),
      (∃ p, RefinesFace (A j) q.val C (atRoots (A k) h) p) ∧
      ∀ i, CompatibleEquisingularOrbit C (leviPoint (A j) (X i)) (leviPoint (A k) (X i))
        (m j i) (m k i)) →
    ∀ j, (∀ i f, Integrable (equisingularDensity (A j) (leviPoint (A j) (X i)) f) (m j i).ν) ∧
      ∃ D : I → Module.Dual ℂ (SchwartzBruhat (Space (G j))),
        (∀ i f, D i f = equisingularLieJ (A j) (leviPoint (A j) (X i)) (m j i) f) ∧
        (∀ i (f : SchwartzBruhat (Space (G j))),
          (∀ g : rationalPoints (G j), f (g • leviPoint (A j) (X i)) = 0) → D i f = 0) ∧
        HoweFinite D

end Langlands.Endoscopy.LieTrace
