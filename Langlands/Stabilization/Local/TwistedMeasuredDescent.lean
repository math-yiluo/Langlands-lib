import Langlands.Stabilization.Local.TwistedMeasuredRows
import Langlands.Stabilization.Local.TwistedParameters

/-! # Descent of the compact sum on a specified locus of Levi parameters -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : LeviTransfers L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {T : Type z} [TopologicalSpace T]

abbrev MeasuredLevi (E : LeviTransfers L) := ∀ i, MeasuredFamily.{w} (E.ambient i)

def MeasuredLevi.Evaluates (B : MeasuredLevi.{w} E) (R : E.rows) : Prop :=
  ∀ i, MeasuredAt (B i) (R i)

abbrev TransferLabels (E : LeviTransfers L) (T : Type z) [TopologicalSpace T] :=
  ∀ i, StableParameter (E.levi i).Y.E T

/-- Finite carrying labels prevent a nonclosed locus from admitting
distributions on its boundary by local constancy of the test functions. -/
def TransferLabels.CarriesOne (Q : TransferLabels E T) (D : Set T)
    (i : E.Idx) (d : stableGeom (E.levi i).Y) : Prop :=
  ∃ W : Set T, W.Finite ∧ W ⊆ D ∧ StableSupport (E.levi i).Y d ((Q i).value ⁻¹' W)

def TransferLabels.Carries (Q : TransferLabels E T) (D : Set T) (d : E.inputs) : Prop :=
  ∀ i, Q.CarriesOne D i (d i)

/-- Inputs for the two cases of VIII.4.1(i) on single transfers. At a
nonprincipal datum the identification with the auxiliary family is needed
only on the stable input being evaluated. -/
structure MeasuredLink (B : MeasuredLevi.{w} E) (Q : TransferLabels E T) (D : Set T)
    (G : N → SourceSpace F) where
  IE : ∀ l, Dist M.tests →ₗ[ℂ] Module.Dual ℂ (sourceChart (G l)).almost.Q
  θ : ∀ l, X.tests.Q →ₗ[ℂ] (sourceChart (G l)).almost.Q
  single : ∀ i J, MeasuredAt (B i) J → ∀ d : stableGeom (E.levi i).Y,
    Q.CarriesOne D i d → ∀ f : X.tests.Q,
    let v := (E.ambient i).individual J d.val
    let P := fun l => IE l ((E.levi i).entry.transfer.dualMap d.val)
    let x := fun l => θ l f
    Nonempty (LinkExpansion.Principal.{0,0,0,0,0} (v f) P x) ∨
      ∃ U : Dist (E.levi i).Y.tests →ₗ[ℂ] Dist X.tests, v = U d.val ∧
        LinkExpansion.Transferred.{0,0,0,0,0,0,0,0,0,0} (W := WeilAt F) U d.val f P x

/-- A representative on the ambient dual. Its geometric interpretation
uses only the transfer image on the stated locus. -/
def MeasuredLink.compact {B : MeasuredLevi.{w} E} {Q : TransferLabels E T} {D : Set T}
    {G : N → SourceSpace F} (H : MeasuredLink B Q D G) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  (∑ l, (H.IE l).flip.comp (H.θ l)).flip

def TwistedMeasuredDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : LeviTransfers L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {T : Type z} [TopologicalSpace T]
    [ZeroDimensionalSpace T] [T2Space T] (P : OrbitParameter M.α T)
    {Q : TransferLabels E T} (_h : MatchingLabels E P Q)
    {B : MeasuredLevi.{w} E} {D : Set T} (H : MeasuredLink B Q D G),
    ∃ R : E.rows, B.Evaluates R ∧ (∀ R', B.Evaluates R' → R' = R) ∧
      (∀ d, Q.Carries D d → E.weighted R d = H.compact (E.transfer d)) ∧
      (∀ d d', Q.Carries D d → Q.Carries D d' → E.transfer d = E.transfer d' →
        E.weighted R d = E.weighted R d') ∧
      (D = Set.univ → E.Descends R ∧
        ∀ δ ∈ sourceGeom M, E.integral R δ = H.compact δ) ∧
      ∀ f, ∃ K : Set T, IsCompact K ∧
        (∀ W ⊆ D, W.Finite → Disjoint W K → ∀ δ ∈ sourceGeom M,
          δ ∈ (sourceTests M.d P).supported W → H.compact δ f = 0) ∧
        ∀ p : L.L.regular, P.value p.val.val ∈ D → P.value p.val.val ∉ K →
          H.compact (M.tests.eval p.val) f = 0

end Langlands.Stabilization.Local.Twisted
