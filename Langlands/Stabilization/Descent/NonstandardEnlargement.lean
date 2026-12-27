import Langlands.Stabilization.Descent.NonstandardComparison
import Langlands.Stabilization.Descent.NonstandardReduction

/-! # Restriction of nonstandard comparison along an enlargement of places -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Classical TensorProduct Local

universe u

variable {F : Type} [Field F] [NumberField F] {V S : Finset (Place F)}
  {A B : Pinned F} {P Q : Pins S}

abbrev incl (h : V ⊆ S) (v : V) : S := ⟨v.val, h v.property⟩

abbrev retain (h : V ⊆ S) (P : Pins S) : Pins V := fun v => P (incl h v)

abbrev extra (V : Finset (Place F)) (P : Pins S) :=
  ∀ v : S, v.val ∉ V → ↥(tests (P v))

/-- Insert fixed tests at all the additional places. -/
def insertTests (h : V ⊆ S) (a : extra V P) (f : TestFamily (retain h P)) : TestFamily P :=
  fun v => if hv : v.val ∈ V then f ⟨v.val, hv⟩ else a v hv

abbrev retainRows (h : V ⊆ S) (R : ∀ v, Rows (P v)) : ∀ v, Rows (retain h P v) :=
  fun v => R (incl h v)

abbrev Comparison.restrict (D : Comparison P Q) (h : V ⊆ S) :
    Comparison (retain h P) (retain h Q) where
  triple v := D.triple (incl h v)
  dg v := D.dg (incl h v)
  dh v := D.dh (incl h v)
  data v := D.data (incl h v)

/-- VII.9.6 (2) evaluated on extensions. The full Levi term is the
coefficient over the larger set with the additional tests inserted. -/
def Expansion {U : Ordinary.{u} A S} {U₀ : Ordinary.{u} A V}
    (h : V ⊆ S) (C : Chart U P) (C₀ : Chart U₀ (retain h P))
    (R : ∀ v, Rows (P v)) (dg : Measures P) (a : extra V P)
    (z : NilTensor (retainRows h R)) : Prop :=
  ∀ f φ ψ, C₀.Extends f φ → C.Extends (insertTests h a f) ψ →
    C₀.value (fun v => dg (incl h v)) φ = C.value dg ψ +
      productEvaluation (spaces (retainRows h R)) (nilSpaces (retainRows h R)) f z

/-- The proper Levi contributions to the two expansions, with common
weights and the covering and local splitting data of VII.9.4–5. -/
def ProperTerms {P₀ Q₀ : Pins V} (D : Comparison P₀ Q₀) (j : D.Maps)
    (I : Type) [Fintype I] (z : NilTensor D.first) (z' : NilTensor D.second) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (w : L → ℂ)
    (p : L → Summand I (Z := ModuleCat.of ℂ (NilTensor D.first))
      (Z' := ModuleCat.of ℂ (NilTensor D.second)) (D.transport j)),
    (∀ l, (p l).D.levi ≠ Set.univ) ∧
    z = ∑ l, w l • splittingContract (p l).s (p l).i (p l).x ∧
    z' = ∑ l, w l • splittingContract (p l).s' (p l).i' (p l).x'

/-- Large-set tensor correspondence descends through the two expansions.
No separate tensor realization at the smaller set is required. -/
def NonstandardEnlargementStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (V S : Finset (Place F))
    (h : V ⊆ S) (U : Ordinary.{u} A S) (W : Ordinary.{u} B S)
    (U₀ : Ordinary.{u} A V) (W₀ : Ordinary.{u} B V) (P Q : Pins S)
    (C : Chart U P) (E : Chart W Q) (C₀ : Chart U₀ (retain h P)) (E₀ : Chart W₀ (retain h Q))
    (D : Comparison P Q) (a : extra V P) (b : extra V Q)
    (z : NilTensor (D.restrict h).first) (z' : NilTensor (D.restrict h).second),
    C.GermConditions → E.GermConditions →
    (∀ v hv, Matches (D.triple v) (D.dg v) (D.dh v) (a v hv) (b v hv)) →
    Expansion h C C₀ D.first D.dg a z → Expansion h E E₀ D.second D.dh b z' →
    (∀ j, (D.restrict h).Identifies j →
      ProperTerms (D.restrict h) j {v : S // v.val ∉ V} z z') →
    D.Correspond C E → (D.restrict h).Correspond C₀ E₀

end Langlands.Stabilization.Descent.Nonstandard
