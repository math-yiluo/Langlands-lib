import Langlands.Stabilization.Local.TwistedLift

/-! # Common parameters for the twisted Levi transfers -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {T : Type z} [TopologicalSpace T]

/-- Agreement only on the strongly regular matching loci of the norm data. -/
def MatchingLabels (E : LeviTransfers L) (P : OrbitParameter M.α T)
    (Q : ∀ i, StableParameter (E.levi i).Y.E T) : Prop :=
  ∀ i (p : (E.levi i).pair.N.rows (E.levi i).Y.E) (x : Regular M.α),
    x.val ∈ (E.levi i).pair.N.locus (E.levi i).Y.E p.val →
    P.value x.val = (Q i).value ((E.levi i).Y.E.project p.val.val)

def TwistedParametersStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L)
    {T : Type z} [TopologicalSpace T] [ZeroDimensionalSpace T] [T2Space T]
    (P : OrbitParameter M.α T) (Q : ∀ i, StableParameter (E.levi i).Y.E T),
    MatchingLabels E P Q →
    (∃ B : LeviParameters E P, B.target = Q) ∧
    ∀ S : Set T, S.Finite → ∀ δ,
      (δ ∈ sourceGeom M ∧ δ ∈ (sourceTests M.d P).supported S) ↔
        ∃ d : E.inputs, E.transfer d = δ ∧
          ∀ i, StableSupport (E.levi i).Y (d i) ((Q i).value ⁻¹' S)

end Langlands.Stabilization.Local.Twisted
