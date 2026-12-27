import Langlands.Stabilization.Ordinary.Local.GermDiagonalTransfer
import Langlands.Stabilization.Ordinary.Local.GermFibreEvaluation

/-! # Inserting the diagonal in the projected sum of the proper Levi terms -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Before transfer, each proper sum consists of its own diagonal term
and contributions indexed by the strictly intermediate source Levis.
For the latter the lifted terms are identified one at a time. -/
def ReindexedProperGerms {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
    {P : ComparisonDomain} {Q : GermPairDomain} {H : Type} [Fintype H]
    (C : ComparisonInputs t L) (m : H → GermPairTerm P Q t L D)
    (i : C.E.Idx) (K : Filter (Dist (C.E.levi i).Y.tests))
    (g : Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist (C.E.levi i).Y.tests)
    (R : ∀ j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests) : Prop :=
  let A := (C.E.ambient i).E
  let n := matrixCenterIndex (C.E.levi i).datum
  ∃ (V : H → Type) (_ : ∀ l, Fintype (V l)) (π : LeviProjection H A.K V),
    (∀ j, π.ambientElliptic j ∧ π.ambientIndex j = matrixCenterIndex (A.entry j).datum) ∧
    ∀ᶠ δ in K, ∃ Y : ∀ j, H → Dist (A.target j).Y.tests,
      (∀ j, R j δ = (C.stable i j).exists_extend.choose (g δ) +
        ∑ l, if π.leviElliptic l (π.project l j) then Y j l else 0) ∧
      ∀ l, LiftedGermRow π n (fun j r => (A.entry j).transfer.dualMap (Y j r)) l
        (m l).rows ((m l).gE ((C.E.levi i).transfer.dualMap δ))

/-- Recover the full fibre hypothesis for the individual expansion
from the proper target decompositions and a compatible map of fibres. -/
def ProperGermReindexingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (C : ComparisonInputs t L) (i : C.E.Idx)
    (B : StableFibres (C.E.levi i).Y) (d : B.T → D.param.T)
    (R : ∀ j, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist ((C.E.ambient i).E.target j).Y.tests),
    let q := (stableTests (C.E.levi i).Y.s B.Q).index
    let V := d ⁻¹' {D.c}
    let K := equisingularNear (C.E.levi i).Y.tests q V (d ⁻¹' equisingularValues L D)
    FibreGermMap D (C.E.levi i) B d →
    ReindexedProperGerms C m i K (shalikaProjection (C.E.levi i).Y.tests q V) R →
    ProperGermFibres C m i K R

end Langlands.Stabilization.Ordinary.Local
