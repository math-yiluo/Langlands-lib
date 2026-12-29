import Langlands.Endoscopy.Tempered.ExponentialRelativeFactorStatement
import Langlands.Endoscopy.TransferFactor.Whittaker

/-! # Absolute Whittaker values on ordinary Lie diagrams -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open ChartRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 2000000 in
/-- At a small toral coordinate on the quasi-split side, the Lie factor
normalized by group exponentiation is the first factor times epsilon. -/
def SmallWhittakerValueStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {S H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K S S H} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (B : GroupFactors C Γ), IsConnectedReductive S → IsConnectedReductive H →
    ∀ (ε : ℂ) Δ, IsWhittakerNormalized B.D B.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B.pair B.art B.j B.s₀ B.sH (LocalField.residueNormalizedAbsoluteValue F) ε Δ →
    ∀ {y : Space H} {x : Space S} (d : C.Diagram y x) (c : FactorChoice d),
      d.z = x →
      B.Small d.target.Z.i d.target.Z.maximal d.target.Y.i d.target.a.hom
        (Additive.ofMul d.target.Z.t) →
      ∀ h g, IsLieExponential H y h → IsLieExponential S x g →
        let w := Δ (rationalCoeffEquiv F H h) (rationalCoeffEquiv F S g)
        w = ε * (c.I : ℂ) * (↑(lieDiscriminantFactor F x / lieDiscriminantFactor F y) : ℂ) ∧
        ∀ E : OrdinaryData S H,
          w * (lieDiscriminantFactor F y : ℂ) = E.Δ y x * (lieDiscriminantFactor F x : ℂ) →
            E.Δ y x = ε * (c.I : ℂ)

end Langlands.Endoscopy.Tempered
