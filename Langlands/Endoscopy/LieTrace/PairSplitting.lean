import Langlands.Endoscopy.LieTrace.WeightedPair
import Langlands.Endoscopy.Weighted.SplittingFaces

/-! # Splitting the two-test Lie algebra integral into face integrals -/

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

/-- The one-variable weight restricted to the chambers containing `Q`. -/
def faceArthurOne (Q : Finset E) (x : rationalPoints G) : ℂ :=
  twistedWeight (leviRoots R Q) a (fun S => chamberHeight A x (Q ∪ S))

/-- Test value and restricted weight on the original stabilizer quotient. -/
def faceWeightedIntegrand (X : Space G) (Q : Finset E) (f : SchwartzBruhat (Space G))
    (q : LeftQuotient (torus G X)) : ℂ :=
  ActionOrbital.orbitFunction (rationalPoints G) X f.val q * faceArthurOne A Q q.out

/-- The normalized face integral before descent of the test function to the Levi. -/
def faceWeightedJ {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X)
    (Q : Finset E) (f : SchwartzBruhat (Space G)) : ℂ :=
  (lieDiscriminantFactor F X : ℂ) * ∫ q, faceWeightedIntegrand A X Q f q ∂(m X hx).ν
end

/-- A common regular displacement splits the weight and the two-test integral.
The first factor uses the opposite face. -/
def PairSplittingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a),
    Nonempty (SplittingFaces R a) ∧ ∀ D : SplittingFaces R a,
      (∀ x y, arthurTwo A x y =
        ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) *
          faceArthurOne A ((D.pair L K).1.image Neg.neg) x * faceArthurOne A (D.pair L K).2 y) ∧
      ∀ {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X),
        IsConnectedReductive G → StabilizerInLevi A X →
        (∀ Q ∈ faces R a, let w := fun q : LeftQuotient (torus G X) => faceArthurOne A Q q.out
          (∀ g, w (Quotient.mk _ g) = faceArthurOne A Q g) ∧ Continuous w ∧
          ∀ f, Integrable (faceWeightedIntegrand A X Q f) (m X hx).ν) ∧
        ∀ f f', regularWeightedPair A m X hx f f' =
          ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) *
            faceWeightedJ A m X hx ((D.pair L K).1.image Neg.neg) f *
            faceWeightedJ A m X hx (D.pair L K).2 f'

end Langlands.Endoscopy.LieTrace
