import Langlands.Stabilization.Ordinary.Local.MixedGermComparison

/-! # Detection by individual matching rows above a source parameter neighbourhood -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}

/-- Transposed matching evaluations all of whose contributing source indices
are ambient regular and have parameter in the given set. -/
def germTransferRows (E : LeviTransfers L) (D : GermCentre M) (U : Set D.param.T) :
    Set (Dist M.tests) :=
  {δ | ∃ (i : E.Idx) (j : (E.levi i).pair.rows.regular),
    (∀ k ∈ ((E.levi i).pair.rows.coeff j).support, k ∈ L.L.regular ∧ D.index k ∈ U) ∧
    δ = (E.levi i).transfer.dualMap ((E.levi i).Y.tests.eval j.val)}

/-- Openness of ambient regularity in the topology induced by the parameter. -/
def GermRegularOpen (L : SourceLevi X M) (D : GermCentre M) : Prop :=
  ∀ k ∈ L.L.regular, ∀ᶠ j in Langlands.Endoscopy.Weighted.classFilter D.index (D.index k), j ∈ L.L.regular

/-- Transfer testing of a quotient test on an open set of parameter values,
and of a weighted slice at the centre. -/
def GermTransferRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L) (D : GermCentre M),
    DescentLaws.{0} → GermRegularOpen L D →
    (∀ U, germTransferRows E D U ⊆ ↑(regularGeom L)) ∧
    (∀ U, IsOpen U → ∀ q : M.tests.Q,
      (∀ k ∈ L.L.regular, D.index k ∈ U → M.tests.eval k q = 0) ↔
      ∀ δ ∈ germTransferRows E D U, δ q = 0) ∧
    (∀ b : Module.Dual ℂ ↥(sourceGeom M), MixedWeightedGermSlice L D b →
      ((∀ δ : sourceGeom M, δ.val ∈ D.distributions → b δ = 0) ↔
        ∃ U ∈ 𝓝 D.c, ∀ δ : sourceGeom M, δ.val ∈ germTransferRows E D U → b δ = 0))

end Langlands.Stabilization.Ordinary.Local
