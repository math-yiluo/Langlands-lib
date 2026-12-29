import Langlands.Endoscopy.Tempered.SmallWhittakerValueStatement
import Langlands.Endoscopy.Tempered.OrdinaryFactorNeighborhoodStatement
import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Whittaker values along rational square dilations -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open ChartRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 2000000 in
/-- The normalized Lie value on a quasi-split diagram is determined by
the group Whittaker normalization on a neighborhood of zero. -/
def WhittakerRayValueStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [Algebra F K] [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {S H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K S S H} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (B : GroupFactors C Γ), IsConnectedReductive S → IsConnectedReductive H →
    ∀ (ε : ℂ) Δ, IsWhittakerNormalized B.D B.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B.pair B.art B.j B.s₀ B.sH (LocalField.residueNormalizedAbsoluteValue F) ε Δ →
    ∀ E : OrdinaryData S H, KernelRows.Homogeneous E →
      (∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ x, E.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential S x g →
          Δ (rationalCoeffEquiv F H h) (rationalCoeffEquiv F S g) *
            (lieDiscriminantFactor F y : ℂ) = E.Δ y x * (lieDiscriminantFactor F x : ℂ)) →
      ∀ {y x} (d : C.Diagram y x) (c : FactorChoice d), d.z = x →
        B.AuxiliaryOn d → y ∈ E.rows → E.image y x → E.Δ y x = ε * (c.I : ℂ)

end Langlands.Endoscopy.Tempered
