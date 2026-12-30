import Langlands.Endoscopy.Tempered.OrdinaryFactorNeighborhoodStatement
import Langlands.Endoscopy.Tempered.RelativeDilationStatement

/-! # Normalizing the Lie factor along square dilations -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme Weighted Weighted.RationalLie HarmonicAnalysis
open LieKernel LieTrace Tempered.ChartRows
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- On each image pair, sufficiently small square dilations exponentiate, and
the group factor recovers the original Lie coefficient with the fourth term. -/
def AlongSquares {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (Δ : rationalPoints H → rationalPoints G → ℂ) (D : OrdinaryData G H) : Prop :=
  ∀ y x, D.image y x → ∀ᶠ t : F in 𝓝[≠] 0,
    (∃ h g, IsLieExponential H (t ^ 2 • y) h ∧ IsLieExponential G (t ^ 2 • x) g) ∧
    ∀ h g, IsLieExponential H (t ^ 2 • y) h → IsLieExponential G (t ^ 2 • x) g →
      Δ h g = D.Δ y x *
        (↑(lieDiscriminantFactor F (t ^ 2 • x) / lieDiscriminantFactor F (t ^ 2 • y)) : ℂ)

/-- Recover the Lie datum, with no choice of a reference pair. -/
def LieNormalizationStatement : Prop :=
  Tempered.ExponentialRelativeFactorStatement → Tempered.ImageDescentStatement →
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → C.CarriesRoots →
    (∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x'),
      ∃ v, OrdinaryContext.RelativeValue d d' v) →
    (∀ {y x} (d : C.Diagram y x), B.AuxiliaryOn d) →
    ∀ Δ, B.Absolute Δ → RelativeWellDefined C ∧
      ∃! D : OrdinaryData G H, OrdinaryGeometry C D ∧ Tempered.KernelRows.Homogeneous D ∧
        AlongSquares Δ D

end Langlands.Endoscopy.Transfer.Exponential
