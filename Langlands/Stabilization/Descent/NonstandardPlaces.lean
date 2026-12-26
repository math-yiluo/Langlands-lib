import Langlands.Endoscopy.Nonstandard.Triple
import Langlands.Endoscopy.Global.EllipticData
import Langlands.Endoscopy.Weighted.FiniteExceptions
import Mathlib.Data.Nat.Totient
import Langlands.Stabilization.Conventions.PrimeBounds

/-! # Places of a global nonstandard endoscopic triple -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Global.CompletionPadic Endoscopy.Weighted Endoscopy.Nonstandard

variable {F : Type} [Field F] [NumberField F]

abbrev Pinned (F : Type) [Field F] := DiagramPinned F (AlgebraicClosure F)

def threshold (A : Pinned F) : ℕ :=
  Conventions.waldspurgerN (Module.finrank ℤ A.datum.X) (Module.finrank F A.lie)

def Unramified (A : Pinned F) (v : FinitePlace F) : Prop :=
  Endoscopy.Global.IsUnramifiedGroup v
    ((GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F (.inr v)))).obj A.group)

variable {A B : Pinned F} (T : Triple A B)

/-- The four conditions on the set of places in MW VI.5.6. -/
def GoodPlaces (V : Finset (Place F)) : Prop :=
  (∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V) ∧
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    Unramified A v ∧ Unramified B v ∧
    threshold A * completionDegree v + 1 < residuePrime v ∧
    threshold B * completionDegree v + 1 < residuePrime v ∧
    ∀ i, IsScaleUnit v (T.b i)

/-- The totient maximum, monotonicity, and a finite enlargement that
retains any further prescribed uniform residue characteristic bound. -/
def NonstandardPlacesStatement : Prop :=
  (Conventions.waldspurgerPsi 0 = 0 ∧ ∀ r : ℕ, 0 < r →
    IsGreatest {m : ℕ | 0 < m ∧ m.totient ≤ r} (Conventions.waldspurgerPsi r)) ∧
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B),
    (∀ V W, V ⊆ W → GoodPlaces T V → GoodPlaces T W) ∧
    ∀ (V : Finset (Place F)) (n : ℕ),
      (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → Unramified A v ∧ Unramified B v) →
      ∃ W : Finset (Place F), V ⊆ W ∧ GoodPlaces T W ∧
        ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ W → n < residuePrime v

end Langlands.Stabilization.Descent.Nonstandard
