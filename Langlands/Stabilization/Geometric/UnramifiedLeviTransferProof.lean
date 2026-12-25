import Langlands.Stabilization.Geometric.UnramifiedLeviTransfer
import Langlands.Stabilization.Geometric.UnramifiedLeviSplittingProof

/-!
# Proof of Proposition 8.1 of the stable trace formula

The functions `s^G_M` satisfy (8.2) for the datum `M' = M` by their recursive definition, and
they are determined by this property. For an elliptic endoscopic datum `M'` with a local model,
(8.2) follows from the reduction of (8.2) to one place.
-/

noncomputable section

universe u v w u' v' w'

namespace Langlands.Stabilization.Geometric

namespace UnramifiedLeviSystem

variable (X : UnramifiedLeviSystem.{u,v,w})

/-- `s^G_M` vanishes unless `V` contains `V_ram(G)`. -/
theorem stableFunction_eq_zero (p : X.Pair) (l : X.stable p) (hU : ¬ X.Unramified p) :
    X.stableFunction p l = 0 := by
  rw [stableFunction, dite_eq_right (fun h => hU h.2)]

/-- The defining recursion of `s^G_M` for quasisplit `G` with `V ⊇ V_ram(G)`. -/
theorem stableFunction_eq (p : X.Pair) (h : X.QuasiSplit p) (hU : X.Unramified p)
    (l : X.stable p) :
    X.stableFunction p l = X.transferred p (X.stableIncl p l) -
      ∑ e : {e : X.Ext p (X.trivial p h) // e ≠ X.self p h},
        X.coeff p _ e.1 * X.stableFunction (X.target p _ e.1)
          (X.transport p _ e.1 (X.trivialClasses p h l)) := by
  rw [stableFunction, dite_eq_left ⟨h, hU⟩]

/-- (8.2) for the datum `M' = M`. -/
theorem transferred_trivial (p : X.Pair) (h : X.QuasiSplit p) (hU : X.Unramified p)
    (l : X.stable p) :
    X.transferred p (X.stableIncl p l) =
      X.endoscopicExpression p (X.trivial p h) (X.trivialClasses p h l) := by
  rw [endoscopicExpression, Fintype.sum_eq_add_sum_subtype_ne _ (X.self p h), X.coeff_self,
    one_mul, X.self_eval p h X.stableFunction l, X.stableFunction_eq p h hU l]
  ring

/-- The functions `s^G_M` are determined on quasisplit pairs by their vanishing for
`V ⊉ V_ram(G)` and by (8.2) for the datum `M' = M`. -/
theorem eq_stableFunction (s : ∀ p, X.stable p → ℂ)
    (h0 : ∀ (p : X.Pair) (l : X.stable p), ¬ X.Unramified p → s p l = 0)
    (h1 : ∀ (p : X.Pair) (h : X.QuasiSplit p), X.Unramified p → ∀ l : X.stable p,
      X.transferred p (X.stableIncl p l) =
        ∑ e, X.coeff p _ e * s (X.target p _ e) (X.transport p _ e (X.trivialClasses p h l))) :
    ∀ p, X.QuasiSplit p → s p = X.stableFunction p := by
  suffices H : ∀ n p, X.dimension p = n → X.QuasiSplit p → s p = X.stableFunction p from
    fun p => H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn h
    funext l
    by_cases hU : X.Unramified p
    · have e1 := h1 p h hU l
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (X.self p h), X.coeff_self, one_mul,
        X.self_eval p h s l] at e1
      have hs : ∀ e : {e : X.Ext p (X.trivial p h) // e ≠ X.self p h},
          s (X.target p _ e.1) = X.stableFunction (X.target p _ e.1) := fun e =>
        ih _ (hn ▸ X.dimension_lt p h e.1 e.2) _ rfl (X.target_quasiSplit p _ e.1)
      rw [X.stableFunction_eq p h hU l, e1,
        Finset.sum_congr rfl (fun e _ => by rw [hs e])]
      ring
    · rw [h0 p l hU, X.stableFunction_eq_zero p l hU]

/-- (8.2) for an elliptic endoscopic datum `M'` with a local model satisfying the inputs of the
reduction to one place. -/
theorem transferred_eq_endoscopic (p : X.Pair) (m : X.Datum p)
    (M : X.LocalModel.{u,v,w,u',v',w'} p m) (l : X.datumClasses p m) :
    X.transferred p (X.image p m l) = X.endoscopicExpression p m l := by
  obtain ⟨l0, rfl⟩ := M.toDatum_surjective l
  rw [← M.transferred_eq, ← M.endoscopic_eq]
  exact (unramifiedLeviReduction.2 M.model M.weightedSplits).2 M.endoscopicSplits
    (fun L q => unramifiedLeviReduction.1 M.model L q (M.inputs L q)) M.top M.places
    M.nonempty l0

/-- The endoscopic expression vanishes if `M'` ramifies at a place of `S ∖ V`. -/
theorem endoscopicExpression_eq_zero (p : X.Pair) (m : X.Datum p) (hm : X.DatumRamified p m)
    (l : X.datumClasses p m) : X.endoscopicExpression p m l = 0 := by
  rw [endoscopicExpression]
  exact Finset.sum_eq_zero fun e _ => by
    rw [X.stableFunction_eq_zero _ _ (X.target_ramified p m e hm), mul_zero]

end UnramifiedLeviSystem

/-- Proposition 8.1 of STF I, with the uniqueness of the functions `s^G_M`. -/
theorem unramifiedLeviTransfer : UnramifiedLeviTransferStatement.{u,v,w,u',v',w'} := fun X =>
  ⟨fun p l hU => X.stableFunction_eq_zero p l hU,
    fun p h hU l => X.transferred_trivial p h hU l,
    fun s h0 h1 => X.eq_stableFunction s h0 h1,
    fun p m M l => X.transferred_eq_endoscopic p m M l,
    fun p m hm l => X.endoscopicExpression_eq_zero p m hm l⟩

end Langlands.Stabilization.Geometric
