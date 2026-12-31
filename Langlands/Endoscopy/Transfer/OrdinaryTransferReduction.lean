import Langlands.Endoscopy.Transfer.OrdinaryNeighborhood
import Langlands.Endoscopy.Transfer.LieNormalization
import Langlands.Endoscopy.Transfer.CompactKernel
import Langlands.Endoscopy.LieGlobal.OrdinaryKernel

/-! # Ordinary local transfer from Lie units and group data on semisimple charts -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.RationalLie
open LieTrace Tempered.ChartRows
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie

universe v z w

/-- Ordinary factor, image and measure data for the transfer problem at the identity.
The stabilizer normalizations are scalars specified on the regular Lie locus. -/
structure OrdinaryGroupData {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) where
  S : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.X.hom]
  [finite : LocallyOfFiniteType S.X.hom]
  red : IsConnectedReductive S
  C : OrdinaryContext (AlgebraicClosure F) X.G S Y.H
  roots : C.CarriesRoots
  values : ∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x'),
    ∃ r, OrdinaryContext.RelativeValue d d' r
  W : Type
  [group : Group W]
  [top : TopologicalSpace W]
  B : GroupFactors C W
  aux : SpectralAuxiliary B
  Δ : rationalPoints Y.H → rationalPoints X.G → ℂ
  absolute : B.Absolute Δ
  source : X.α = Iso.refl X.G
  target : Y.θ = Iso.refl Y.H
  auxiliary : Y.φ = Iso.refl Y.J
  trivial : X.D.ω = 1
  row : ∀ p : Descent.Rows A, QuasiSplitRow C (Y.E.project p.val.val)
  lift : ∀ h g, Tempered.ChartRows.Matching C h g → ∃ p : Descent.Rows A, Y.E.project p.val.val = h
  locus : ∀ (p : Descent.Rows A) g, g ∈ A.N.locus Y.E p.val ↔
    Tempered.ChartRows.Matching C (Y.E.project p.val.val) g
  factor : ∃ b : ℂˣ, ∀ᶠ z in 𝓝 (1 : rationalPoints Y.J), ∀ p : Descent.Rows A, p.val.val = z →
    ∀ i : ↥(A.reps p).reps, rawFactor A.A p.val i.val = (b : ℂ) * Δ (Y.E.project z) i.val.val
  rG : TorusMass X.G
  rS : TorusMass S
  rH : TorusMass Y.H
  masses : TorusMass.Compatible C rG rS rH
  src : ∀ (p : Regular X.α) x, LieKernel.Regular X.G x → IsLieExponential X.G x p.val →
    HasCompactMass (X.D.full p).dh (rG.value x)
  tgt : ∀ (q : Regular Y.φ) y, LieKernel.Regular Y.H y →
    neutralPoints (Y.S.projection q).i = (rationalTwist Y.θ).centralizer (Y.E.project q.val) →
    IsLieExponential Y.H y (Y.E.project q.val) → HasCompactMass (Y.S.measures q).dh (rH.value y)

/-- Transfer near the identity and, by semisimple descent, for all rows. Each
nonempty semisimple piece uses ordinary group data on its connected centralizers. -/
def OrdinaryTransferReductionStatement : Prop :=
  LieKernel.KernelExistenceStatement.{0} → LieGlobal.OrdinaryKernelStatement →
  LieTrace.OrdinaryUnitStatement →
  Tempered.ExponentialRelativeFactorStatement → Tempered.ImageDescentStatement →
  Tempered.GeometricChartStatement.{0} → Tempered.SmallStableStatement.{0} →
  Tempered.StableDiscriminantStatement.{0} → Tempered.OrdinaryCutoffStatement →
  Tempered.QuasiSplitRowsStatement → Tempered.OrdinarySourceChartStatement.{0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y),
    (Nonempty (OrdinaryGroupData A) → Descent.AtIdentity A) ∧
    ∀ {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
      (C : Descent.Parameters A S T), ZeroDimensionalSpace T →
      (∀ t, (∀ᶠ p in C.near t, A.N.locus Y.E p.val = ∅) ∨
        ∃ D : Descent.Chart.{0,v,z,w} C t, D.Relative ∧
          (∀ f, ∃ h, D.Restricts f h) ∧ D.Lifts ∧ ∀ i, Nonempty (OrdinaryGroupData (D.lower i))) →
      ∀ f : X.tests.Test, ∃ g : Y.tests.Test, Matches A.A f g

end Langlands.Endoscopy.Transfer.Exponential
