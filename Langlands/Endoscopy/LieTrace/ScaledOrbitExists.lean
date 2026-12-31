import Langlands.Endoscopy.LieTrace.EquisingularOrbital
import Langlands.Endoscopy.LieTrace.RegularHowe

/-! # Small dilations of equisingular Lie algebra elements -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u w

/-- Every sufficiently small nonzero dilation has compatible group orbit data
for the given full stabilizer measure. The last clause supplies the small-scale
hypothesis of `EquisingularOrbitalStatement`. -/
def ScaledOrbitExistsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a),
    (A.parabolic A.base).z = 1 → (∀ p, Nonempty (A.Jordan p)) →
    ∀ (Y : Space M) {dg : Ambient G} (m : OrbitMeasure dg.val (torus G (leviPoint A Y))),
    StabilizerInLevi A (leviPoint A Y) →
    ∀ {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization}
      {e : OpenPartialHomeomorph (Space G) (rationalPoints G)}, IsTraceChart N e →
    (∃ U ∈ 𝓝 (0 : F), ∀ s : Fˣ, (s : F) ∈ U →
      Nonempty (ScaledOrbit A (leviPoint A Y) m e s)) ∧
    (∀ V ∈ 𝓝 (0 : F), ∃ s : Fˣ, (s : F) ∈ V ∧
      Nonempty (ScaledOrbit A (leviPoint A Y) m e s))

end Langlands.Endoscopy.LieTrace
