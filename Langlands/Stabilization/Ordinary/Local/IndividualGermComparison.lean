import Langlands.Stabilization.Ordinary.Local.StableFibreGermCharts

/-! # Reduction of germ comparison to one stable semisimple fibre -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- At every centre value on the target, compare on the whole stable
geometric space over each sufficiently close allowed parameter. -/
def IndividualFibreAgreement {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (e : LocalWeightedDatum M (WeilAt F))
    (B : StableFibres e.Y) (d : B.T → D.param.T)
    (a : Dist e.Y.tests →ₗ[ℂ] Dist X.tests) (g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ c ∈ d ⁻¹' {D.c}, ∀ᶠ b in 𝓝 c, d b ∈ equisingularValues L D →
    ∀ δ ∈ B.over b, a δ = g (e.transfer.dualMap δ)

/-- With the individual formula for the endoscopic germ, comparison on
single stable fibres suffices. It is also necessary when individual
transfer preserves the source filter condition. -/
def IndividualGermComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (C : ComparisonInputs t L)
    (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (B : C.E.Fibres) (d : ∀ i, (B i).T → D.param.T)
    (h : ∀ i j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    let K := fun i => equisingularNear (C.E.levi i).Y.tests
      (stableTests (C.E.levi i).Y.s (B i).Q).index ((d i) ⁻¹' {D.c})
      ((d i) ⁻¹' equisingularValues L D)
    let τ := fun i => (C.E.levi i).transfer.dualMap
    let a := fun i => endoscopicWeighted (fun j => ((C.E.ambient i).E.entry j).entry)
      (matrixCenterIndex (C.E.levi i).datum) (h i)
    PairedGermExpansion C U m gE g →
    (∀ i, FibreGermMap D (C.E.levi i) (B i) (d i)) →
    (∀ i, ∀ᶠ δ in K i, a i δ = gE (τ i δ)) →
    let W := ∀ i, IndividualFibreAgreement L D (C.E.levi i) (B i) (d i) (a i) g
    (W ↔ ∀ i, ∀ᶠ δ in K i, a i δ = g (τ i δ)) ∧
    (W → EndoscopicGermIdentity L D U gE g) ∧
    ((∀ i, Tendsto (τ i) (K i) (D.near (equisingularSupport L))) →
      EndoscopicGermIdentity L D U gE g → W)

end Langlands.Stabilization.Ordinary.Local
