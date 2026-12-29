import Langlands.Endoscopy.LieTrace.WeightedOrbital
import Langlands.Endoscopy.Weighted.HeightSplitting

/-! # Face expansion for the conjugate of a regular weighted orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)

/-- The contribution of the face `Q` to `v_M(y g⁻¹)`, before parabolic descent. -/
def orbitalFaceWeight (Q : Finset E) (g y : rationalPoints G) : ℂ :=
  twistedWeight (leviRoots R Q) a (fun S => chamberHeight A y (Q ∪ S)) *
    splittingFunction R a Q (faceHeight R a
      (chamberHeight A (y * g⁻¹) - chamberHeight A y) Q)

/-- The normalized integral of one face term on the original orbit. -/
def orbitalFaceJ {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X)
    (Q : Finset E) (g : rationalPoints G) (f : SchwartzBruhat (Space G)) : ℂ :=
  (lieDiscriminantFactor F X : ℂ) * ∫ q, ActionOrbital.orbitFunction (rationalPoints G) X
    f.val q * orbitalFaceWeight A Q g q.out ∂(m X hx).ν
end

/-- Splitting of the conjugation defect over the proper faces, with descent to
quotient representatives and absolute convergence of each term. -/
def OrbitalFacesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X),
    IsConnectedReductive G → StabilizerInLevi A X →
    ∀ g : rationalPoints G,
      (∀ Q ∈ faces R a, let w := fun q : LeftQuotient (torus G X) => orbitalFaceWeight A Q g q.out
        (∀ y, w (Quotient.mk _ y) = orbitalFaceWeight A Q g y) ∧ Continuous w ∧
        ∀ f : SchwartzBruhat (Space G), Integrable (fun q =>
          ActionOrbital.orbitFunction (rationalPoints G) X f.val q * w q) (m X hx).ν) ∧
      ∀ f f' : SchwartzBruhat (Space G), (∀ z, f' (g • z) = f z) →
        weightedJ A m X hx f' = weightedJ A m X hx f +
          ∑ Q ∈ (faces R a).erase ∅, orbitalFaceJ A m X hx Q g f

end Langlands.Endoscopy.LieTrace
