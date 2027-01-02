import Langlands.Endoscopy.LieTrace.EquisingularOrbital

/-! # Comparison of perturbed group and Lie orbital sums -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local GMFamily Filter _root_.Topology Classical
open Langlands.Stabilization.Local.Weighted (leviCorrection offRootWalls)
open Weighted.LogGerm (Torus)
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 110000

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
  (D : ArthurData (Iso.refl G) (Iso.refl M) R a T)

/-- The untwisted Levi used in a term of the sum, including the initial Levi. -/
structure ShiftLevi (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (R : Finset E) (L : Submodule ℝ E) where
  group : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom group.X.hom]
  [finite : LocallyOfFiniteType group.X.hom]
  incl : M ⟶ group
  A : ArthurHeights (Iso.refl G) (Iso.refl group) R L

attribute [instance] ShiftLevi.affine ShiftLevi.finite

/-- Use the initial heights at `a` exactly as in `ArthurData.weight`. -/
def shiftLevi (h : ∀ L, (D.larger L).twist = Iso.refl _) (L : leviSpaces R a) :
    ShiftLevi G M R L.val :=
  if he : L.val = a then
    { group := M, incl := 𝟙 M, A := he.symm ▸ D.A }
  else
    { group := (D.larger L).group, incl := (D.larger L).incl,
      A := (h L) ▸ (D.larger L).heights }

/-- The sum of Lie integrals with the coefficients of a group perturbation. -/
def liePerturbation (h : ∀ L, (D.larger L).twist = Iso.refl _)
    {p : rationalPoints M} {J : D.A.Jordan p} (Q : ArthurCorrection J R a)
    (t : Torus F T) (Z : Space G) {dg : Ambient G} (m : OrbitMeasure dg.val (torus G Z))
    (f : SchwartzBruhat (Space G)) : ℂ :=
  ∑ L : leviSpaces R a, leviCorrection R a L.val (D.arthurFamily Q t) *
    equisingularLieJ (shiftLevi D h L).A Z m f

/-- Chart, stabilizer and measure conditions at one shift. -/
def MatchesPerturbation {p : rationalPoints M} (C : PointCentralizer (Iso.refl M) p)
    {dg : Ambient G} (n : OrbitMeasure dg.val (D.stabilizer C))
    (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (s : Fˣ)
    (t : Torus F T) (Z : Space G) (m : OrbitMeasure dg.val (torus G Z)) : Prop :=
  s • Z ∈ e.source ∧ D.A.point (D.cen t * p) = e (s • Z) ∧ StabilizerInLevi D.A Z ∧
    ∃ le : D.stabilizer C ≤ torus G Z, Nonempty (Components le n m)
end

/-- The finite-component comparison at a fixed shift and transport of the group limit. -/
def ShiftComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (D : ArthurData (Iso.refl G) (Iso.refl M) R a T)
    (h : ∀ L, (D.larger L).twist = Iso.refl _)
    {p : rationalPoints M} (J : D.A.Jordan p) (Q : ArthurCorrection J R a)
    (C : PointCentralizer (Iso.refl M) p) {dg : Ambient G}
    (n : OrbitMeasure dg.val (D.stabilizer C))
    {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization}
    {e : OpenPartialHomeomorph (Space G) (rationalPoints G)}, IsTraceChart N e →
    ∀ {s : Fˣ} {f : SchwartzBruhat (Space G)} {φ : SchwartzBruhat (rationalPoints G)},
    ChartExtension e s f φ →
    let b := fun t Z => sqrtDiscriminant (Iso.refl G) (D.A.point (D.cen t * J.s)) *
      (componentIndex (D.stabilizer C) (torus G Z) : ℂ)
    (∀ t Z (m : OrbitMeasure dg.val (torus G Z)), MatchesPerturbation D C n e s t Z m →
      (∀ L, Integrable (D.density 1 C φ t L) n.ν ↔
        Integrable (equisingularDensity (shiftLevi D h L).A Z f) m.ν) ∧
      orbitalFactor Z * D.arthurSum J Q C n 1 φ t = b t Z * liePerturbation D h Q t Z m f) ∧
    ∀ {I : Type v} (l : Filter I) [l.NeBot] (t : I → Torus F T) (Z : I → Space G)
      (m : ∀ i, OrbitMeasure dg.val (torus G (Z i))) (r : I → ℂ) (c : ℂ),
      Tendsto t l (𝓝[offRootWalls R a F D.χ] 1) → Tendsto r l (𝓝 c) →
      (∀ᶠ i in l, MatchesPerturbation D C n e s (t i) (Z i) (m i) ∧
        b (t i) (Z i) ≠ 0 ∧ orbitalFactor (Z i) = r i * b (t i) (Z i)) →
      (∃ z, Tendsto (D.arthurSum J Q C n 1 φ) (𝓝[offRootWalls R a F D.χ] 1) (𝓝 z)) →
      Tendsto (fun i => liePerturbation D h Q (t i) (Z i) (m i) f) l
        (𝓝 (c * D.arthurWeightedJ J Q C n 1 φ))

end Langlands.Endoscopy.LieTrace
