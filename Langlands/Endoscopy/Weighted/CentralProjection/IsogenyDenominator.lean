import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.RepresentationTheory.Invariants

/-! # Denominators in the torus maps of twisted descent -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Module

universe i x y u v

variable {Y Γ : Type*} [AddCommGroup Y] [Group Γ]

/-- Restriction of fixed characters to the fixed cocharacters. -/
def fixedPull (ρ : Representation ℤ Γ Y) :
    ρ.dual.invariants →+ Dual ℤ ρ.invariants :=
  ((ρ.invariants.subtype.dualMap).comp ρ.dual.invariants.subtype).toAddMonoidHom

/-- Cocharacters killed by every root. -/
def centralLattice (D : BasedDatum) : Submodule ℤ D.Y :=
  ⨅ i, LinearMap.ker (D.datum.root' i)

/-- Cocharacters of the maximal torus of the simply connected cover. -/
abbrev corootLattice (D : BasedDatum) : Submodule ℤ D.Y := D.datum.flip.rootSpan ℤ

/-- Pullback by multiplication of the connected center and the simply connected cover. -/
def centralPull (D : BasedDatum) :
    D.X →+ Dual ℤ (centralLattice D) × Dual ℤ (corootLattice D) :=
  (((centralLattice D).subtype.dualMap.prod (corootLattice D).subtype.dualMap).comp
    D.datum.toLinearMap).toAddMonoidHom

/-- Explicit prime-to-residue-characteristic annihilators for the two character cokernels. -/
def IsogenyDenominatorStatement : Prop :=
  ∀ (p : ℕ), p.Prime →
    (∀ {Y : Type u} {Γ : Type v} [AddCommGroup Y] [Free ℤ Y] [Module.Finite ℤ Y] [Group Γ] [Finite Γ]
      (ρ : Representation ℤ Γ Y), Function.Injective ρ → finrank ℤ Y + 1 < p →
      ¬ p ∣ Nat.card Γ ∧ ∀ χ : Dual ℤ ρ.invariants, Nat.card Γ • χ ∈ (fixedPull ρ).range) ∧
    ∀ (D : BasedDatum.{i,x,y}), finrank ℤ D.Y + 1 < p →
      ¬ p ∣ Nat.card D.datum.flip.weylGroup ∧
      ∀ χ : Dual ℤ (centralLattice D) × Dual ℤ (corootLattice D),
        Nat.card D.datum.flip.weylGroup • χ ∈ (centralPull D).range

end Langlands.Endoscopy.Weighted.CentralProjection
