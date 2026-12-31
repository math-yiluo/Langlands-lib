import Langlands.Endoscopy.LieTrace.OrbitalDiscriminant
import Langlands.Endoscopy.LieTrace.WeightedOrbital
import Langlands.Endoscopy.LieTrace.GroupKernel
import Langlands.TraceFormula.Local.EquisingularJLawsStatement

/-! # Equisingular weighted orbital integrals on the Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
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
  (X : Space G) {dg : Ambient G} (m : OrbitMeasure dg.val (torus G X))

/-- Half-discriminant for an arbitrary element. -/
def orbitalFactor (X : Space G) : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (orbitalDiscriminant F X))

/-- Weighted integrand on the quotient by the full rational stabilizer.
The weight is independent of representatives under `StabilizerInLevi`. -/
def equisingularDensity (f : SchwartzBruhat (Space G)) (q : LeftQuotient (torus G X)) : ℂ :=
  ActionOrbital.orbitFunction (rationalPoints G) X f.val q * quotientOne A X q

/-- Waldspurger III.1, using the determinant on the quotient by the
centralizer of the semisimple part and the orbit of the full element. -/
def equisingularLieJ (f : SchwartzBruhat (Space G)) : ℂ :=
  orbitalFactor X * ∫ q, equisingularDensity A X f q ∂m.ν

/-- A group point in the exponential chart at the indicated scale, with its
Jordan data and counting normalization on the rational components. -/
structure ScaledOrbit (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (s : Fˣ) where
  source : s • X ∈ e.source
  p : rationalPoints M
  image : A.point p = e (s • X)
  jordan : A.Jordan p
  C : PointCentralizer (Iso.refl G) (A.point p)
  hs : A.EquisingularAt C
  measure : OrbitMeasure dg.val (neutralPoints C.i)
  le : neutralPoints C.i ≤ torus G X
  components : Components le measure m
end

/-- The exponential comparison with rational component count, absolute
convergence, linearity, orbit support and compatibility on regular orbits. -/
def EquisingularOrbitalStatement : Prop :=
  EquisingularJLawsStatement.{u,w,w} → GroupKernelStatement.{u} →
  OrbitalDiscriminantStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    (X : Space G) {dg : Ambient G} (m : OrbitMeasure dg.val (torus G X)),
    StabilizerInLevi A X →
    ∀ {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization}
      {e : OpenPartialHomeomorph (Space G) (rationalPoints G)}, IsTraceChart N e →
    (∀ s (B : ScaledOrbit A X m e s),
      (rationalTwist (Iso.refl G)).centralizer (A.point B.p) = torus G X ∧
      ∀ f φ, ChartExtension e s f φ →
        Integrable (equisingularDensity A X f) m.ν ∧
        orbitalFactor X * A.equisingularJ volume B.jordan B.C B.hs B.measure 1 φ =
          sqrtDiscriminant (Iso.refl G) (A.point B.jordan.s) *
            (componentIndex (neutralPoints B.C.i) (torus G X) : ℂ) * equisingularLieJ A X m f) ∧
    (∀ (hx : Regular G X) (n : Measures G dg), n X hx = m →
      equisingularLieJ A X m = weightedJ A n X hx) ∧
    ((∀ V ∈ 𝓝 (0 : F), ∃ s : Fˣ, (s : F) ∈ V ∧ Nonempty (ScaledOrbit A X m e s)) →
      (∀ f, Integrable (equisingularDensity A X f) m.ν) ∧
      ∃ D : Module.Dual ℂ (SchwartzBruhat (Space G)),
        (∀ f, D f = equisingularLieJ A X m f) ∧
        ∀ f : SchwartzBruhat (Space G), (∀ g : rationalPoints G, f (g • X) = 0) → D f = 0)

end Langlands.Endoscopy.LieTrace
