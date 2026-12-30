import Langlands.Stabilization.Ordinary.Local.EllipticGermDescent
import Langlands.Stabilization.Ordinary.Local.IndividualGermComparison

/-! # From elliptic centralizer families to the ordinary germ identity -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Families on which elliptic descent is available. Every choice of
eventual subsets still spans the nearby allowed stable fibres. -/
def EllipticGermFamilies {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
    (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X)
    (K : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y)
    {e : LocalWeightedDatum M (WeilAt F)} (A : AmbientTransfers X e)
    (B : StableFibres e.Y) (d : B.T → D.param.T)
    (h : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A.E.target j).Y.tests) : Prop :=
  ∃ (ι : Type) (Ω : ι → Type) (l : ∀ i, Filter (Ω i)) (δ : ∀ i, Ω i → Dist e.Y.tests),
  (∀ S : ∀ i, Set (Ω i), (∀ i, S i ∈ l i) →
    ∀ c ∈ d ⁻¹' {D.c}, ∀ᶠ b in 𝓝 c, d b ∈ equisingularValues L D →
      B.over b ≤ ⨆ i, Submodule.span ℂ (δ i '' S i)) ∧
  ∀ i, ∃ E : EllipticGermDescent I D U (l i) (e.transfer.dualMap ∘ δ i)
    (fun j => matrixEndoscopicFactor e.datum (A.E.entry j).datum)
    (fun x j => (A.E.entry j).transfer.dualMap (h j (δ i x))),
    E.Reduction ∧ ∀ y k, (E.W y).Proper k (K k) (u k)

/-- Compare individual germs on whole stable fibres and recover the endoscopic
germ on the original Levi using compatible lifts and the invariant recursion. -/
def NoncentralGermComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) {P : ComparisonDomain} {Q : GermPairDomain}
    {H : Type} [Fintype H] (m : H → GermPairTerm P Q t L D),
    let I := C.invariant
    ∀ (K : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
      (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    RawOrbitalExpansion I D K u U g → LowerGermRecursion I D K u →
    invariantProperTerms I K u =ᶠ[D.near (equisingularSupport L)]
      (I.integral.comp D.ordinary + invariantMiddle m : Dist M.tests →ₗ[ℂ] Dist X.tests) →
    ∀ (B : C.E.Fibres) (d : ∀ i, (B i).T → D.param.T)
      (R h : ∀ i j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    (∀ i, FibreGermMap D (C.E.levi i) (B i) (d i)) →
    let N := fun i => equisingularNear (C.E.levi i).Y.tests
      (stableTests (C.E.levi i).Y.s (B i).Q).index (d i ⁻¹' {D.c}) (d i ⁻¹' equisingularValues L D)
    (∀ i, TargetGermCharts U (C.E.ambient i).E.entry (N i)
      (fun j => (C.stable i j).exists_extend.choose) (R i) (h i) ∧
      ProperGermFibres C m i (N i) (R i)) →
    (∀ i, EllipticGermFamilies I D U K u (C.E.ambient i) (B i) (d i) (h i)) →
    let a := fun i => endoscopicWeighted (fun j => ((C.E.ambient i).E.entry j).entry)
      (matrixCenterIndex (C.E.levi i).datum) (h i)
    (∀ i, IndividualFibreAgreement L D (C.E.levi i) (B i) (d i) (a i) g) ∧
    PairedGermExpansion C U m g g ∧
    ∀ gE, D.Expansion U (equisingularSupport L) (C.E.integral C.stable) (endoscopicMiddle m) gE →
      EndoscopicGermIdentity L D U gE g

end Langlands.Stabilization.Ordinary.Local
