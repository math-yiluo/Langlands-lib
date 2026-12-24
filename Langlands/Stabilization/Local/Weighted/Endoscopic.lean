import Langlands.Stabilization.Local.Weighted.Stable

/-! # Endoscopic sums on a local Levi and their descent to geometric distributions -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {X M : SourceSpace F}

/-- The ambient data over an elliptic Levi datum in MW II.1.12.
The target Levi coordinates use the same auxiliary space as the Levi transfer. -/
structure AmbientTransfers (X : SourceSpace F) (e : LocalWeightedDatum M (WeilAt F)) where
  elliptic : e.datum.IsElliptic
  nonzero : matrixCenterIndex e.datum ≠ 0
  E : CentralParameters X e.dual e.cocycle e.datum.s false
  levi : ∀ i, TargetLevi (E.target i).Y e.Y

/-- Stable integrals at all the ambient parameters, in the target measures. -/
abbrev AmbientTransfers.Rows {e : LocalWeightedDatum M (WeilAt F)}
    (A : AmbientTransfers X e) :=
  ∀ i, stableGeom e.Y →ₗ[ℂ] Dist (A.E.target i).Y.tests

/-- Individual integral of II.1.12, including the full Levi center index. -/
def AmbientTransfers.individual {e : LocalWeightedDatum M (WeilAt F)}
    (A : AmbientTransfers X e) (S : A.Rows) : Dist e.Y.tests →ₗ[ℂ] Dist X.tests :=
  endoscopicWeighted (fun i => (A.E.entry i).entry) (matrixCenterIndex e.datum)
    (fun i => (S i).exists_extend.choose)

/-- A family of elliptic relevant Levi data with their ordinary transfers.
The image condition records the geometric surjectivity of I.5.7. -/
structure LeviTransfers (L : SourceLevi X M) where
  Idx : Type
  [finite : Fintype Idx]
  levi : Idx → LocalWeightedDatum M (WeilAt F)
  ambient : ∀ i, AmbientTransfers X (levi i)
  image :
    let A := fun i => (levi i).entry
    let U : ∀ i, Submodule ℂ (Dist (A i).target) := fun i => stableGeom (levi i).Y
    LinearMap.range (leviTransferSum A U) = sourceGeom M

attribute [instance] LeviTransfers.finite

variable {L : SourceLevi X M}

namespace LeviTransfers

variable (E : LeviTransfers L)

abbrev inputs := ∀ i, stableGeom (E.levi i).Y

abbrev rows := ∀ i, (E.ambient i).Rows

/-- Sum of ordinary distribution transfers. -/
def transfer : E.inputs →ₗ[ℂ] Dist M.tests :=
  leviTransferSum (fun i => (E.levi i).entry) (fun i => stableGeom (E.levi i).Y)

/-- Sum of the II.1.12 integrals on the same tuple. -/
def weighted (S : E.rows) : E.inputs →ₗ[ℂ] Dist X.tests :=
  weightedFamilySum (fun i => (E.levi i).entry) (fun i => stableGeom (E.levi i).Y)
    (fun i => (E.ambient i).individual (S i))

/-- The vanishing assertion needed for the choice of decomposition in II.1.15. -/
def Descends (S : E.rows) : Prop :=
  LinearMap.ker E.transfer ≤ LinearMap.ker (E.weighted S)

/-- MW II.1.15 in the coordinates of the invariant quotient. -/
def integral (S : E.rows) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  endoscopicIntegral (fun i => (E.levi i).entry) (fun i => stableGeom (E.levi i).Y)
    (fun i => (E.ambient i).individual (S i))

end LeviTransfers

/-- Rows at a fixed triplet and source Levi. The ordinary choice uses
the induced ambient systems of II.1.11 on the stable terms. -/
structure ComparisonInputs (t : LocalTriplet X) (L : SourceLevi X M) where
  invariant : InvariantInputs L
  E : LeviTransfers L
  stable : E.rows
  descends : E.Descends stable

/-- The system-dependent variant uses the same invariant rows as the
stable recursion. All systems use the same family of Levi transfers. -/
structure ComparisonInputsB (t : LocalTriplet X) (L : SourceLevi X M) where
  inner : StableInputs t L
  E : LeviTransfers L
  variant : LocalSystemB X → E.rows
  descends : ∀ B, E.Descends (variant B)

end Langlands.Stabilization.Local.Weighted
