import Langlands.Endoscopy.LieTrace.RegularConjugation

/-! # Howe finiteness for regular weighted Lie algebra orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory SimultaneousTransfer LieParabolic
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v w t

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R S : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)

/-- Regard the same heights over an equal set of roots. -/
def atRoots (h : R = S) : ArthurHeights (Iso.refl G) (Iso.refl M) S a := h ▸ A

/-- The image of the Levi element in the ambient Lie algebra. -/
def leviPoint (X : Space M) : Space G := incl (A.parabolic A.base) X
end

/-- The regular case of Howe finiteness for a system of compatible weighted
orbital integrals closed under passage to proper faces. -/
def RegularHoweStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : Type t} (R : Λ → Finset E)
    (G : Λ → GroupScheme (Spec (CommRingCat.of F)))
    [∀ j, IsAffineHom (G j).X.hom] [∀ j, LocallyOfFiniteType (G j).X.hom]
    (A : ∀ j, ArthurHeights (Iso.refl (G j)) (Iso.refl M) (R j) a)
    {dg : ∀ j, Ambient (G j)} (m : ∀ j, Measures (G j) (dg j))
    {I : Type v} (X : I → Space M)
    (hx : ∀ j i, Regular (G j) (leviPoint (A j) (X i))),
    (∃ K : Set (Space M), IsCompact K ∧ ∀ i, ∃ y ∈ K, ∃ g : rationalPoints M, X i = g • y) →
    (∀ j i, StabilizerInLevi (A j) (leviPoint (A j) (X i))) →
    (∀ j (q : ProperFace (R j) a), ∃ (k : Λ)
      (C : LeviCoordinates (Iso.refl (G j)) (Iso.refl (G k))) (h : R k = leviRoots (R j) q.val),
      (∃ p, RefinesFace (A j) q.val C (atRoots (A k) h) p) ∧
      ∀ i, CompatibleFaceOrbit C (m j) (m k) (leviPoint (A j) (X i)) (hx j i)
        (leviPoint (A k) (X i)) (hx k i)) →
    ∀ j, ∃ D : I → Module.Dual ℂ (SchwartzBruhat (Space (G j))),
      (∀ i f, D i f = weightedJ (A j) (m j) (leviPoint (A j) (X i)) (hx j i) f) ∧ HoweFinite D

end Langlands.Endoscopy.LieTrace
