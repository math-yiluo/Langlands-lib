import Langlands.Stabilization.Geometric.UnramifiedLeviSplitting

/-!
# Proposition 8.1 of the stable trace formula

J. Arthur, *A stable trace formula I. General expansions* (2002), §8, pp. 104–107. For a large
finite set `S ⊇ V` of places, Proposition 8.1 gives functions `s^G_M(ℓ)` on `L(M^V_S)`, for `G`
quasisplit, such that the function `r^G_M(ℓ)` of (8.1) equals the endoscopic expression (8.2) for
every elliptic endoscopic datum `M'` of `M`.
-/

noncomputable section

universe u v w u' v' w'

namespace Langlands.Stabilization.Geometric

/-- The unramified Levi data of STF I, §8, on the set `S ∖ V` of places.

The index `Pair` runs over the pairs `(G, M)` of a group and a Levi subgroup. For each pair and
each elliptic endoscopic datum `M'` of `M`, `Ext p m` indexes the set `𝓔_{M'}(G)`. Each of its
elements gives a quasisplit pair `(G̃', M̃')` with coefficient `ι_{M'}(G, G')`. For quasisplit `G`,
the datum `M' = M` contains the term `G' = G`, with coefficient `1`, and the other terms have
smaller dimension. -/
structure UnramifiedLeviSystem where
  /-- The pairs `(G, M)` of a group and a Levi subgroup. -/
  Pair : Type u
  /-- `G` is quasisplit. -/
  QuasiSplit : Pair → Prop
  /-- `V` contains `V_ram(G)`. -/
  Unramified : Pair → Prop
  /-- The dimension of `G`, or any natural number that decreases along proper endoscopic
  data. -/
  dimension : Pair → ℕ
  /-- The set `L^E(M^V_S)`. -/
  endo : Pair → Type v
  /-- The function `r^G_M(ℓ) = Σ_k Δ_{K∩M}(ℓ, k) r^G_M(k)` of (8.1). -/
  transferred : ∀ p, endo p → ℂ
  /-- The set `L(M^V_S)`. -/
  stable : Pair → Type v
  /-- The canonical embedding of `L(M^V_S)` into `L^E(M^V_S)`. -/
  stableIncl : ∀ p, stable p → endo p
  /-- The elliptic endoscopic data `M'` of `M`. -/
  Datum : Pair → Type w
  /-- `M'` ramifies at some place of `S ∖ V`. -/
  DatumRamified : ∀ p, Datum p → Prop
  /-- The set `L((M')^V_S)`. -/
  datumClasses : ∀ p, Datum p → Type v
  /-- The map `ℓ' ↦ ℓ` from `L((M')^V_S)` to `L^E(M^V_S)`. -/
  image : ∀ p m, datumClasses p m → endo p
  /-- The set `𝓔_{M'}(G)`. -/
  Ext : ∀ p, Datum p → Type w
  [extFintype : ∀ p m, Fintype (Ext p m)]
  [extDecEq : ∀ p m, DecidableEq (Ext p m)]
  /-- The pair `(G̃', M̃')` attached to `G' ∈ 𝓔_{M'}(G)`. -/
  target : ∀ p m, Ext p m → Pair
  target_quasiSplit : ∀ p m e, QuasiSplit (target p m e)
  /-- If `M'` ramifies at a place of `S ∖ V`, so does each `G̃'`. -/
  target_ramified : ∀ p m e, DatumRamified p m → ¬ Unramified (target p m e)
  /-- The identification of `L((M')^V_S)` with `L(M̃'^V_S)`. -/
  transport : ∀ p m e, datumClasses p m → stable (target p m e)
  /-- The coefficient `ι_{M'}(G, G')`. -/
  coeff : ∀ p m, Ext p m → ℂ
  /-- The datum `M' = M` for quasisplit `G`. -/
  trivial : ∀ p, QuasiSplit p → Datum p
  /-- The identification of `L(M^V_S)` with the elements of the datum `M' = M`. -/
  trivialClasses : ∀ p h, stable p → datumClasses p (trivial p h)
  image_trivial : ∀ p h l, image p (trivial p h) (trivialClasses p h l) = stableIncl p l
  /-- The term `G' = G` of `𝓔_M(G)`. -/
  self : ∀ p h, Ext p (trivial p h)
  coeff_self : ∀ p h, coeff p (trivial p h) (self p h) = 1
  /-- The term `G' = G` gives back the pair `(G, M)` and the element `ℓ`. -/
  self_eval : ∀ p h (s : ∀ q, stable q → ℂ) (l : stable p),
    s (target p (trivial p h) (self p h)) (transport p (trivial p h) (self p h)
      (trivialClasses p h l)) = s p l
  /-- The other terms of `𝓔_M(G)` have smaller dimension. -/
  dimension_lt : ∀ p h e, e ≠ self p h → dimension (target p (trivial p h) e) < dimension p

namespace UnramifiedLeviSystem

variable (X : UnramifiedLeviSystem.{u,v,w})

attribute [instance] UnramifiedLeviSystem.extFintype UnramifiedLeviSystem.extDecEq

open Classical in
/-- The function `s^G_M(ℓ)` (STF I, p. 105). It vanishes unless `G` is quasisplit and `V`
contains `V_ram(G)`. Otherwise it is defined inductively by
`s^G_M(ℓ) = r^G_M(ℓ) - Σ_{G' ∈ 𝓔⁰_M(G)} ι_M(G, G') s^{G̃'}_M(ℓ)`. -/
def stableFunction (p : X.Pair) (l : X.stable p) : ℂ :=
  if h : X.QuasiSplit p ∧ X.Unramified p then
    X.transferred p (X.stableIncl p l) -
      ∑ e : {e : X.Ext p (X.trivial p h.1) // e ≠ X.self p h.1},
        X.coeff p _ e.1 * stableFunction (X.target p _ e.1)
          (X.transport p _ e.1 (X.trivialClasses p h.1 l))
  else 0
termination_by X.dimension p
decreasing_by exact X.dimension_lt p h.1 e.1 e.2

/-- The endoscopic expression `Σ_{G' ∈ 𝓔_{M'}(G)} ι_{M'}(G, G') s^{G̃'}_{M̃'}(ℓ')` of (8.2). -/
def endoscopicExpression (p : X.Pair) (m : X.Datum p) (l : X.datumClasses p m) : ℂ :=
  ∑ e, X.coeff p m e * X.stableFunction (X.target p m e) (X.transport p m e l)

/-- A local model of the pair `p = (G, M)` and the datum `m = M'` on the places `S ∖ V`.
It satisfies the inputs of the reduction to one place, and its functions for the
ambient group `G` on `S ∖ V` are the function (8.1) and the endoscopic expression (8.2). -/
structure LocalModel (p : X.Pair) (m : X.Datum p) where
  /-- The data of the reduction to one place. -/
  model : UnramifiedLeviSplitting.{u',v',w'}
  /-- The ambient group `G` among the Levi subgroups containing `M`. -/
  top : model.Levi
  /-- The set `S ∖ V`. -/
  places : Finset model.Place
  nonempty : places.Nonempty
  /-- The identification of the elements of `M'` on `S ∖ V`. -/
  toDatum : model.endoClasses places → X.datumClasses p m
  toDatum_surjective : Function.Surjective toDatum
  transferred_eq : ∀ l, model.transferred top places l = X.transferred p (X.image p m (toDatum l))
  endoscopic_eq : ∀ l, model.endoscopic top places l = X.endoscopicExpression p m (toDatum l)
  weightedSplits : model.WeightedSplits
  endoscopicSplits : model.EndoscopicSplits
  inputs : ∀ (L : model.Levi) (q : model.Place), model.SingleInputs L q

end UnramifiedLeviSystem

/-- Proposition 8.1 of STF I, with the uniqueness of the functions `s^G_M`.

1. `s^G_M` vanishes unless `V` contains `V_ram(G)`.
2. For quasisplit `G` with `V ⊇ V_ram(G)`, (8.2) holds for the datum `M' = M`.
3. `s^G_M` is the unique function on quasisplit pairs with properties 1 and 2.
4. Let `M'` be an elliptic endoscopic datum of `M`. Suppose a local model on `S ∖ V`
   satisfies the splitting formulas and the local inputs at each place. Then (8.2) holds:
   `r^G_M(ℓ) = Σ_{G' ∈ 𝓔_{M'}(G)} ι_{M'}(G, G') s^{G̃'}_{M̃'}(ℓ')`. The hypothesis
   `V ⊇ V_fund(G)` of Arthur's statement enters through the local inputs: it is the condition
   under which the generalized fundamental lemma supplies them.
5. If `M'` ramifies at a place of `S ∖ V`, the endoscopic expression vanishes. With 4, `r^G_M(ℓ)`
   vanishes for such `M'`. -/
def UnramifiedLeviTransferStatement : Prop :=
  ∀ X : UnramifiedLeviSystem.{u,v,w},
    (∀ (p : X.Pair) (l : X.stable p), ¬ X.Unramified p → X.stableFunction p l = 0) ∧
    (∀ (p : X.Pair) (h : X.QuasiSplit p), X.Unramified p → ∀ l : X.stable p,
      X.transferred p (X.stableIncl p l) =
        X.endoscopicExpression p (X.trivial p h) (X.trivialClasses p h l)) ∧
    (∀ s : ∀ p, X.stable p → ℂ,
      (∀ (p : X.Pair) (l : X.stable p), ¬ X.Unramified p → s p l = 0) →
      (∀ (p : X.Pair) (h : X.QuasiSplit p), X.Unramified p → ∀ l : X.stable p,
        X.transferred p (X.stableIncl p l) =
          ∑ e, X.coeff p _ e * s (X.target p _ e)
            (X.transport p _ e (X.trivialClasses p h l))) →
      ∀ p, X.QuasiSplit p → s p = X.stableFunction p) ∧
    (∀ (p : X.Pair) (m : X.Datum p), X.LocalModel.{u,v,w,u',v',w'} p m →
      ∀ l : X.datumClasses p m, X.transferred p (X.image p m l) = X.endoscopicExpression p m l) ∧
    (∀ (p : X.Pair) (m : X.Datum p), X.DatumRamified p m →
      ∀ l : X.datumClasses p m, X.endoscopicExpression p m l = 0)

end Langlands.Stabilization.Geometric
