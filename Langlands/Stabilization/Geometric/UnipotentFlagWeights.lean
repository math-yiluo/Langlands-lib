import Langlands.Stabilization.Geometric.LeviRearrangement
import Langlands.Stabilization.Geometric.UnipotentFlagOrbits
import Langlands.Stabilization.Geometric.UnramifiedLeviSplitting

/-! # The multiplicities and the new place in unipotent flag sums

Use the orbit calculation of STF I, Lemma 10.2, and the one-place
reduction of Proposition 8.1 on the factors in the flag reindexing.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v t

namespace Langlands.Stabilization.Geometric.FlagOrbits

attribute [local instance] finite overFinite

variable {X : Type u} {Y : Type v} (P : FlagOrbits X Y) (a : X → ℂ) (d : Y → ℂ)

/-- Labels over one Levi datum and one orbit of extensions. `copies` indexes
product labels transported along the Weyl and outer automorphism orbits.
`inner` allows the Levi on the product side to come from an inner form. -/
structure FibreLabels (b : P.Orbit) (g : P.Over b) where
  pair : LeviPairOrbit.{t}
  inner : LeviWeylAction.{t}
  relative : inner.relative.group ≃* pair.ambient.relative.group
  copies : Type t
  flags : {y // P.flag y = some ⟨b,g⟩} ≃ copies × pair.Left
  products : {x // P.orbit x = some b} ≃ copies × inner.levis.Orbit × pair.ambient.relative.Orbit
  flagWeight : ∀ y, P.flag y = some ⟨b,g⟩ → d y = pair.leftWeight
  productWeight : ∀ x, P.orbit x = some b → a x = inner.ratio * pair.leviCoefficient
  extensionWeight : (P.iota b g : ℂ) =
    (Nat.card pair.extensions.Orbit : ℂ) * pair.extensionCoefficient

private theorem sum_fibre {I : Type u} [Fintype I] {J : Type v} (p : I → Prop)
    [DecidablePred p] (e : {i // p i} ≃ J) (w : I → ℂ) (c : ℂ) (h : ∀ i, p i → w i = c) :
    (∑ i with p i, w i) = (Nat.card J : ℂ) * c := by
  calc
    _ = ∑ i : {i // p i}, w i.val := Finset.sum_subtype _ (by simp) w
    _ = ∑ _i : {i // p i}, c := Finset.sum_congr rfl (fun i _ => h i.val i.property)
    _ = _ := by rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; simp

/-- The fibre weights result from the two orbit counts and the equality
of relative Weyl group orders for the corresponding Levis. -/
theorem counts_of_labels [Fintype X] [Fintype Y]
    (hweyl : LeviRearrangementStatement.{t,t,t,t})
    (L : ∀ b g, P.FibreLabels.{u,v,t} a d b g) : P.Counts a d := by
  intro b g
  let E := L b g
  have hw : (Nat.card E.pair.ambient.levis.Orbit : ℂ) * E.pair.ambient.ratio =
      (Nat.card E.inner.levis.Orbit : ℂ) * E.inner.ratio := by
    rw [hweyl.1, hweyl.1, Nat.card_congr E.relative.toEquiv]
  rw [sum_fibre _ E.flags d _ E.flagWeight, sum_fibre _ E.products a _ E.productWeight,
    E.extensionWeight, Nat.card_prod, Nat.cast_mul, mul_assoc, hweyl.2.1 E.pair]
  unfold LeviPairOrbit.Right LeviPairOrbit.rightWeight
  simp only [Nat.card_prod, Nat.cast_mul]
  linear_combination (Nat.card E.copies : ℂ) * Nat.card E.pair.ambient.relative.Orbit *
    Nat.card E.pair.extensions.Orbit * E.pair.leviCoefficient * E.pair.extensionCoefficient * hw

variable {F : Type t} [Field F] (q : FinitePlace F) (r : X → ℂ) (s : Y → ℂ)

/-- A local model at the added place. The two identifications concern the
transferred integral and the endoscopic expression separately. -/
structure AtPlace (b : P.Orbit) where
  model : UnramifiedLeviSplitting.{t,t,t}
  place : model.Place ↪ FinitePlace F
  v : model.Place
  at_q : place v = q
  ambient : model.Levi
  element : model.endoClasses {v}
  inputs : model.SingleInputs ambient v
  transferred : model.transferred ambient {v} element = r (P.rep b)
  endoscopic : model.endoscopic ambient {v} element =
    ∑ g, (P.iota b g : ℂ) * s (P.lift ⟨b,g⟩)

theorem integralLaw_of_single (hsingle : UnramifiedLeviSingleStatement.{t,t,t})
    (L : ∀ b, P.AtPlace q r s b) : P.IntegralLaw r s := by
  intro b
  rw [← (L b).transferred, ← (L b).endoscopic]
  exact hsingle (L b).model (L b).ambient (L b).v (L b).inputs (L b).element

end Langlands.Stabilization.Geometric.FlagOrbits
