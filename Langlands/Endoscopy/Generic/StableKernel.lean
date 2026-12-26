import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # Stability of the sum of kernel values over a stable orbit -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

/-- Identity endoscopy on one Lie algebra, with factor one on each stable class. -/
def identityLieData {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] : OrdinaryData H H := by
  classical
  exact {
    rows := {y | Regular H y}
    image := fun y x => x ∈ LieKernel.stable H K y
    Δ := fun y x => if x ∈ LieKernel.stable H K y then 1 else 0
    support := by intro y x; split <;> simp_all }

/-- Pointwise comparison for identity endoscopy implies stability in the second
argument of the kernel summed over the stable class of the first argument. -/
def StableKernelStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ),
    OrdinaryComparison K (identityLieData K H) Q Q →
    ∀ y, Regular H y → ∀ (Y : Orbits H (LieKernel.stable H K y)) w v,
    Regular H w → Regular H v → v ∈ LieKernel.stable H K w →
      (∑ j, Q.iHat (Y.point j) v) = ∑ j, Q.iHat (Y.point j) w

end Langlands.Endoscopy.Generic
