import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.Endoscopy.Weighted.RegularParameter

/-! # Pinned groups and derived covers over an unramified quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory LocalDuality Nonstandard

variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {A M : BasedDatum.{0,0,0}} {π : UnramifiedQuotient k Γ}

abbrev StarAction (Γ : Type) [Group Γ] (M : BasedDatum.{0,0,0}) :=
  Γ →* basedAutomorphisms M.datum M.base

/-- The datum and action are those of an actual Galois pinning, with the
star action factored through the prescribed quotient. -/
inductive UnramifiedPinning (π : UnramifiedQuotient k Γ) :
    (M : BasedDatum.{0,0,0}) → StarAction Γ M → Type 1 where
  | ofPin (m : DiagramPinned k (SeparableClosure k)) (ρ : StarAction Γ m.datum)
      (star : ρ.comp π.proj = pinningStar m.pin) : UnramifiedPinning π m.datum ρ

namespace UnramifiedPinning
variable {α : StarAction Γ A} {μ : StarAction Γ M}

def pinned (m : UnramifiedPinning π M μ) : DiagramPinned k (SeparableClosure k) :=
  match m with | .ofPin d _ _ => d

/-- Full fixed centre for the absolute Galois action. -/
def fixed (m : UnramifiedPinning π M μ) : Subgroup (DualTorus M) := by
  cases m with
  | ofPin d _ _ => exact pinnedFixedCentre d.datum (pinningStar d.pin)

/-- A simply connected derived cover in the two chosen pinnings, with the
specified integral map of cocharacters and correspondence of roots. -/
def IsCover (a : UnramifiedPinning π A α) (m : UnramifiedPinning π M μ)
    (f : a.pinned.group ⟶ m.pinned.group) (e : A.Y →ₗ[ℤ] M.Y) (j : A.I ≃ M.I) : Prop := by
  cases a with
  | ofPin d _ _ =>
    cases m with
    | ofPin h _ _ => exact IsDiagramLieCover d.pin h.pin f e j

end UnramifiedPinning

/-- Computing the fixed centre and transporting the covering coroots and
star action through a common unramified quotient. -/
def UnramifiedCoverStatement (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ] : Prop :=
  ∀ (π : UnramifiedQuotient k Γ) (M : BasedDatum.{0,0,0}) (μ : StarAction Γ M)
    (m : UnramifiedPinning π M μ),
    m.fixed = pinnedFixedCentre M μ ∧
    (∀ γ, (μ γ).val.indexEquiv '' M.simple = M.simple) ∧
    ∀ (A : BasedDatum.{0,0,0}) (α : StarAction Γ A) (a : UnramifiedPinning π A α)
      (f : a.pinned.group ⟶ m.pinned.group) (e : A.Y →ₗ[ℤ] M.Y) (j : A.I ≃ M.I),
      a.IsCover m f e j → (∀ i, e (A.datum.coroot i) = M.datum.coroot (j i)) ∧
      ∀ γ y, e ((α γ).val.coweightEquiv.symm y) = (μ γ).val.coweightEquiv.symm (e y)

end Langlands.Endoscopy.Weighted
