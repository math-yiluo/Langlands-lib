import Langlands.Stabilization.Ordinary.Local.StableFibreGermCharts

/-! # Image of the coordinate filters under dual Levi transfer -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Partition each allowed parameter fibre by finitely many invariant
clopens, each piece lying over one rational equisingular class. -/
def RationalGermCuts {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    (D : GermCentre M) : Prop :=
  ∀ c ∈ equisingularValues L D, ∃ (I : Type) (_ : Fintype I)
    (V : I → OrbitCut (rationalTwist M.α)) (O : I → Set (rationalPoints M.G)),
    (∀ i, EquisingularClass L false (O i)) ∧
    (∀ x, D.param.P.value x = c → ∃! i, x ∈ (V i).carrier) ∧
    ∀ i x, D.param.P.value x = c → x ∈ (V i).carrier → x ∈ overSemisimple M.α (O i)

/-- Transfer preserves support along the parameter maps. With rational
cuts the source germ filter is exactly the image of the tuple filter. -/
def GermTransferFilterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (L : SourceLevi X M) (D : GermCentre M) (E : LeviTransfers L)
    (P : E.Fibres) (d : ∀ i, (P i).T → D.param.T),
    (∀ i, FibreGermMap D (E.levi i) (P i) (d i)) →
    let q := fun i => (stableTests (E.levi i).Y.s (P i).Q).index
    let τ := fun i => (E.levi i).transfer.dualMap
    let K := fun i => equisingularNear (E.levi i).Y.tests (q i)
      (d i ⁻¹' {D.c}) (d i ⁻¹' equisingularValues L D)
    let B := ⨅ i, comap (fun b : E.inputs => (b i).val) (K i)
    let N := D.near (equisingularSupport L)
    (∀ i U, ∀ δ ∈ supportedOn (E.levi i).Y.tests (q i) (d i ⁻¹' U),
      τ i δ ∈ sourceGeom M ⊓ supportedOn M.tests D.index U) ∧
    (RationalGermCuts L D → (∀ i, Tendsto (τ i) (K i) N) ∧ map E.transfer B = N)

end Langlands.Stabilization.Ordinary.Local
