import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # Integral torus charts and the bounded supports of ordinary rows -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

universe u

section
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A maximal torus defined over `F` whose Lie algebra contains the given point, with the
coordinate of the point. Unlike `RegularChart`, nothing is asked of the centralizer. -/
structure TorusChart (x : Space G) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G
  maximal : IsMaximalTorus i
  t : lieKernel T.toGrp F
  point : Lie.targetMap i F t = x.toMul

/-- The torus chart underlying a regular chart. -/
def RegularChart.toTorus {x : Space G} (X : RegularChart x) : TorusChart x :=
  ⟨X.T, X.i, X.maximal, X.t, X.point⟩

variable (K : Type u) [Field K] [Algebra F K]

/-- The differential of a character of the chart torus over `K`, evaluated at the chart
coordinate. -/
def TorusChart.value {x : Space G} (X : TorusChart x) (α : splitCharacters F K X.T) : K :=
  let T := X.T.toGrp
  let t := (Lie.kernelBaseChangeEquiv F K T K).symm (lieKernelMap T (Algebra.ofId F K) X.t)
  (Lie.characterValue α t.val : DualNumber K).snd

/-- After scaling by `c`, every character of the chart torus takes a value integral over
the valuation ring at the chart coordinate. -/
def TorusChart.Integral [ValuativeRel F] {x : Space G} (X : TorusChart x) (c : F) : Prop :=
  ∀ α, IsIntegral 𝒪[F] (algebraMap F K c * X.value K α)
end

/-- Clopen sets, unions of stable classes, recognizing integrality on every torus chart and
exhausting the Lie algebra. -/
def ChartCutoffStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∃ U : F → Set (Space G), (∀ c, IsClopen (U c)) ∧
      (∀ c (g : rationalPoints G) x, g • x ∈ U c ↔ x ∈ U c) ∧
      (∀ c x, ∀ y ∈ stable G K x, x ∈ U c ↔ y ∈ U c) ∧
      (∀ c x (X : TorusChart x), x ∈ U c ↔ X.Integral K c) ∧
      ∀ x, ∃ c ∈ 𝒪[F], c ≠ 0 ∧ x ∈ U c

/-- The stable classes of the elements having an integral torus chart after a fixed nonzero
scaling meet a single compact set up to rational conjugacy. -/
def ChartCompactnessStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G → ∀ c : F, c ≠ 0 →
      BoundedOrbits G {y | ∃ x, ∃ X : TorusChart x, X.Integral K c ∧ y ∈ stable G K x}

/-- A rational element conjugate over `K` into the Lie algebra of a maximal torus of the base
change to `K` lies in the Lie algebra of a maximal torus defined over `F`. -/
def TorusChartsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of K))}
      (i : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G), IsMaximalTorus i →
    ∀ (x : Space G) (g : GeometricLie.Points K G) (v : lieKernel T.toGrp K),
      adjoint G K g (GeometricLie.extend K G x).val =
        Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K (Lie.targetMap i K v)) →
      Nonempty (TorusChart x)

/-- The stable class of an element with a torus chart is a finite union of rational orbits. -/
def SemisimpleRepsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ x : Space G, Nonempty (TorusChart x) → Nonempty (Orbits G (stable G K x))

/-- Both fibres of the diagram correspondence are finite unions of rational orbits: over each
row in `G`, and over each regular element of `G` in `H`. -/
def DiagramFibresStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
      IsConnectedReductive H →
      (∀ y ∈ C.Rows, Nonempty (Orbits G {x | Nonempty (C.Diagram y x)})) ∧
      ∀ z, Regular G z → Nonempty (Orbits H {w | Nonempty (C.Diagram w z)})

/-- Integral torus charts, the finiteness of semisimple stable classes and of the diagram
fibres give the finite fibres and the bounded support comparison of the ordinary rows. -/
def OrdinaryBoundsReductionStatement : Prop :=
  ChartCutoffStatement.{u} → ChartCompactnessStatement.{u} → TorusChartsStatement.{u} →
    SemisimpleRepsStatement.{u} → DiagramFibresStatement.{u} → OrdinaryBoundsStatement.{u}

end Langlands.Endoscopy.LieTrace
