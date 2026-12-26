import Langlands.Endoscopy.Generic.OrbitalBounds
import Langlands.Endoscopy.Generic.WeylRows
import Langlands.Endoscopy.Generic.StableKernel
import Langlands.Endoscopy.Generic.KernelCosets

/-! # Matching for ordinary Lie algebra rows in coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u o y z t

/-- The geometric and analytic assumptions for passing from ordinary kernel
comparison to matched tests. The last comparison is identity endoscopy on the target. -/
structure OrdinaryIntegrals {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (m : Measure Ω) (p : Ω → OrdinaryRow K D)
    {T : Type t} [TopologicalSpace T] (c : Space H → T) : Prop where
  source : P.IsKernel
  target : Q.IsKernel
  finite : OrdinaryFinite K D
  cutoffs : (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D)
  image : ∀ y ∈ D.rows, ∀ x, D.image y x → Regular G x
  regular : ∀ y ∈ D.rows, ∀ v ∈ LieKernel.stable H K y, Regular H v
  section_continuous : Continuous (fun w => (p w).y)
  invariant : ∀ y ∈ D.rows, ∀ v ∈ LieKernel.stable H K y, ContinuousAt c v ∧ c v = c y
  inducing : Topology.IsInducing (fun w => c (p w).y)
  howe : ∀ C : Set (Space H), BoundedOrbits H C → ∀ d : C → Distribution (Space H),
    (∀ x f, d x f = Q.J x.val f) → HoweFinite d
  bounded : ∀ x, Regular H x → ∀ L : Set (Space H), IsCompact L → ∃ M : ℝ, ∀ v ∈ L, ‖Q.iHat x v‖ ≤ M
  integrals : ∃ (C : Cartans G) (E : Cartans H), ∀ V : ∀ x, Regular G x → Reverse K D x,
    Disintegration P Q C E V m p
  comparison : OrdinaryComparison K D P Q
  identity : OrdinaryComparison K (identityLieData K H) Q Q

/-- The common kernel criterion and the equivalence of the coordinate row
equations with ordinary matching on the two Lie algebras. -/
def OrdinaryKernelStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (m : Measure Ω) (p : Ω → OrdinaryRow K D)
    {W : Type t} [TopologicalSpace W] (c : Space H → W)
    {Y : Type y} [TopologicalSpace Y] {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z]
    (a : Space G ≃ₜ Y) (b : Space H ≃ₜ+ Z)
    (A : OrdinaryRow K D → Distribution Y) (B : OrdinaryRow K D → Distribution Z)
    (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z)),
    OrdinaryIntegrals D P Q m p c →
    (∀ i f, A i f = (ordinarySource K D).values P (pullback a f) i) →
    (∀ i g, B i g = (ordinaryTarget K D).values Q (pullback b.toHomeomorph g) i) →
    (∀ f, pullback a (T f) = P.hat (pullback a f)) →
    (∀ g, pullback b.toHomeomorph (U g) = Q.hat (pullback b.toHomeomorph g)) →
    KernelMatching.{o} A B T U (P.gamma / Q.gamma) ∧
    ∀ f g, (∀ i, A i f = B i g) ↔
      OrdinaryMatches K D P Q (pullback a f) (pullback b.toHomeomorph g)

end Langlands.Endoscopy.Generic
