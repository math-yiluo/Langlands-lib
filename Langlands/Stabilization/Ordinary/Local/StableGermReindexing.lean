import Langlands.Stabilization.Ordinary.Local.GermFibreEvaluation
import Langlands.Stabilization.Ordinary.Local.StableGermExpansion

/-! # Reindexing the stable recursion including the identity parameter -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
  {S : StableInputs t L} {P : StabilityDomain} {Q : StableGermDomain} {H : Type}

/-- Project the unit to the unit, keeping one extra value for all
nonelliptic projections, which have zero lower weight. -/
def stableGermProjection (m : H → StableGermTerm P Q S D)
    (p : ∀ l, S.E.K → Option (Option (m l).lower.E.K)) :
    LeviProjection H (Option S.E.K) (fun l => Option (Option (m l).lower.E.K)) where
  project l
    | none => some none
    | some j => p l j
  ambientElliptic _ := True
  ambientIndex
    | none => 1
    | some j => matrixCenterIndex (S.E.entry j).datum
  leviElliptic _ v := v.isSome
  leviIndex l
    | none => 0
    | some none => 1
    | some (some j) => matrixCenterIndex ((m l).lower.E.entry j).datum

/-- At the unit use the stable germ. At each other elliptic parameter
use the transfer of its stable target term. -/
def stableGermArguments (S : StableInputs t L)
    (h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
    (δ : Dist M.tests) (y : Dist X.tests) : Option (Option S.E.K) → Dist X.tests
  | none => 0
  | some none => y
  | some (some j) => (S.E.entry j).transfer.dualMap (h j δ)

/-- A stable integral on the unit column and transferred proper terms
on the remaining columns. -/
def stableGermColumns (Z : LocalSystemB X) (m : H → StableGermTerm P Q S D)
    (δ : Dist M.tests) (Y : ∀ j, H → Dist (S.E.target j).Y.tests) :
    Option S.E.K → H → Dist X.tests
  | none, l => (m l).rows.integral Z ((m l).g δ)
  | some j, l => (S.E.entry j).transfer.dualMap (Y j l)

/-- Target decompositions before transfer, the stable subtraction identity
at smaller Levis, and termwise lifts for all elliptic lower arguments. -/
def ReindexedStableGerms [Fintype H] (Z : LocalSystemB X) (m : H → StableGermTerm P Q S D)
    (C : ∀ l, ComparisonInputsB t (m l).levi.upper)
    (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests)
    (R : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests) : Prop :=
  ∃ (p : ∀ l, S.E.K → Option (Option (m l).lower.E.K))
    (h : ∀ l j, Dist M.tests →ₗ[ℂ] Dist ((m l).lower.E.target j).Y.tests),
    ∀ᶠ δ in D.near (stableEquisingularSupport L S.levi),
      ∃ Y : ∀ j, H → Dist (S.E.target j).Y.tests,
        (∀ j, R j δ = (S.lower Z j).exists_extend.choose (D.ordinary δ) +
          ∑ l, if (stableGermProjection m p).leviElliptic l (p l j) then Y j l else 0) ∧
        ∀ l, (m l).g δ = stableWeighted (fun j => ((m l).lower.E.entry j).entry)
          (k l) (h l) δ ∧
          ∀ v, LiftedGermFibre (stableGermProjection m p) (stableGermColumns Z m δ Y) l
            (some v) ((C l).atSystem Z)
            (stableGermArguments (m l).lower (h l) δ ((m l).g δ) (some v))

end

/-- MW II.2.5 (6), including recovery of the lower invariant arguments. -/
def StableGermReindexingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M)
    (S : StableInputs t L) (Z : LocalSystemB X) (P : StabilityDomain)
    (Q : StableGermDomain) (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D)
    (C : ∀ l, ComparisonInputsB t (m l).levi.upper)
    (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests)
    (R : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests),
    ReindexedStableGerms Z m C k R → StableProperGermFibres Z m C k R

end Langlands.Stabilization.Ordinary.Local
