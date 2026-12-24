import Langlands.Stabilization.Geometric.UnipotentClass
import Langlands.Stabilization.Geometric.UnipotentRationalLabels
import Langlands.Stabilization.Geometric.UnipotentFactorization

/-! # Restriction of rational unipotent classes and measured rows -/

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

open Descent

/-- The tagged conjugacy class of a rational element in the product over `V`. -/
noncomputable def GlobalKGroup.rationalClassAt {F : Type u} [Field F] [NumberField F]
    (G : GlobalKGroup F)
    (V : Finset (Place F)) (i : G.Index) (x : (G.component i).points) :
    Σ j, ConjClasses (G.ComponentPoints V (G.indices V j)) :=
  ⟨i, ConjClasses.mk (G.rationalAt V i x)⟩

/-- Forget the added places on rational labels. When both families are
indexed by these labels, the tensor-test row has just one possible entry,
with its value determined by the orbital ratios and the added integral. -/
def UnipotentRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ (G : GlobalKGroup F) {V S : Finset (Place F)}, V ⊆ S →
      ∃! π : ↥(G.rationalUnipotentLabels S) → ↥(G.rationalUnipotentLabels V),
        Function.Surjective π ∧ ∀ y i x, (G.component i).Unipotent x →
          y.val = G.rationalClassAt S i x → (π y).val = G.rationalClassAt V i x) ∧
    ∀ [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
      (Y : A.Enlargement S) (K : ∀ i, Levels (A.G.component i).G),
      (∀ i, HyperspecialOutside A.V (K i)) →
      ∀ {B : Type t} [Fintype B] {C : Type s} (P : A.D.UnipotentLifts B) (Q : Y.SplitLifts C)
        (E : B ≃ ↥(A.G.rationalUnipotentLabels A.V))
        (H : C ≃ ↥(A.G.rationalUnipotentLabels S)),
        (∀ x, (E x).val = (P.rep x).unipotentFactorClass) →
        (∀ y, (H y).val = (Q.rep y).unipotentFactorClass) →
        ∃ ρ : C → B, Function.Surjective ρ ∧ ∀ y,
          (P.rep (ρ y)).unipotentFactorClass =
            A.G.rationalClassAt A.V (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x) ∧
          Q.original y = (P.rep (ρ y)).orbitalClass ∧
          ∀ (g : Y.P.tests) (a : B → ℂ),
            (∀ f : A.T.space, OrbitalLift.value (Q.measure y) (Y.P.tensor f g) =
              ∑ x, a x * OrbitalLift.value (P.measure x) f) ↔
            ∀ x, a x = if x = ρ y then
              (Q.ratio y : ℂ) * Y.P.orbital (Q.added y) g / (P.ratio x : ℂ) else 0

end Langlands.Stabilization.Geometric
