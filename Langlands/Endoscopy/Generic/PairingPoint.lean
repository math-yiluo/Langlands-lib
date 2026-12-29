import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

/-! # A point criterion for torsion in a torus complex -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Principal SimultaneousTransfer
universe u v w

/-- A power of the point lifts along the differential, and the corrected
first cochain has finite range. -/
def FinitePointLift {Γ : Type u} {A : Type v} {B : Type w}
    [Group Γ] [CommGroup A] [CommGroup B] (C : TorusComplex Γ A B)
    (x : (Γ → A) × B) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ u : A, x.2 ^ k = C.d u ∧
    (Set.range (fun g => x.1 g ^ k / (C.boundary u).1 g)).Finite

/-- The point criterion with regularity of all powers for use in pairings. -/
def RegularPointLift {Γ : Type u} {A : Type v} {B : Type w}
    [Group Γ] [CommGroup A] [CommGroup B] (C : TorusComplex Γ A B)
    (x : (Γ → A) × B) : Prop :=
  FinitePointLift C x ∧ ∀ n : ℕ, C.regular (x ^ n).1

/-- Torsion modulo boundaries is detected by a lift with finite correction.
On either side of a pairing it implies finite order of the inverse value. -/
def PairingPointStatement : Prop :=
  (∀ {Γ : Type u} {A : Type v} {B : Type w} [Group Γ] [CommGroup A] [CommGroup B]
      (C : TorusComplex Γ A B) (x : (Γ → A) × B), C.IsCycle x →
      (FinitePointLift C x ↔ ∃ n : ℕ, 0 < n ∧ ∃ v : A, x ^ n = C.boundary v) ∧
      ((Set.range x.1).Finite → (∀ v, (Set.range fun g => C.act₀ g v).Finite) →
        (FinitePointLift C x ↔ ∃ k : ℕ, 0 < k ∧ ∃ u : A, x.2 ^ k = C.d u))) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (p : PairingTerm F),
    RegularPointLift p.X p.geometric ∨ RegularPointLift p.Y p.dual →
      (∃ n : ℕ, 0 < n ∧ p.deltaImp ^ n = 1) ∧ ‖(p.deltaImp : ℂ)‖ = 1

end Langlands.Endoscopy.Generic
