import Langlands.Endoscopy.Generic.IdentityComparison

/-! # The ordinary kernel comparison at the identity datum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

/-- For identical pinnings, identity cocharacter map and twist, trivial
endoscopic element and cochain, the relative values exist and are one.
The ordinary kernel theorem then applies to the stable identity relation. -/
def IdentityValuesStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K H H H), C.pinH = C.pinS →
    HEq C.ell (AddEquiv.refl (cocharacterLattice C.pinH.toSplitPinning.torus)) →
    C.twist = MulEquiv.refl _ → C.datum.s = 1 → (∀ σ, C.u σ = 1) →
    (∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x') (v : ℂ),
      OrdinaryContext.RelativeValue d d' v ↔ v = 1) ∧
    OrdinaryGeometry C (unitDiagramData C) ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ),
      C.Compatible Q Q Q → LieGlobal.OrdinaryKernels.{u} →
      OrdinaryComparison K (identityLieData K H) Q Q

end Langlands.Endoscopy.Generic
