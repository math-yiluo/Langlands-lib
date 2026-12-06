import Langlands.BaseChange.CyclicProductQuotient
import Mathlib.Algebra.Group.Conj
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Twisted conjugacy of cyclic tuples -/

noncomputable section

open Langlands.TraceFormula

namespace Langlands.BaseChange

universe u

/-- Shift the entries of a tuple by one step, with cyclic wraparound. -/
def cyclicTupleShift (G : Type u) [Group G] (m : ℕ) :
    (Fin (m + 1) → G) →* (Fin (m + 1) → G) where
  toFun x i := x (finRotate (m + 1) i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Twisted conjugacy for cyclic shift of a tuple is ordinary conjugacy
of its ordered product. -/
def CyclicTupleConjugacyStatement : Prop :=
  ∀ (G : Type u) [Group G] (m : ℕ) (a b : Fin (m + 1) → G),
    (∃ x, twistedConj (cyclicTupleShift G m) x a = b) ↔
      IsConj (List.ofFn a).prod (List.ofFn b).prod

/-- Specify the first conjugating component and all but the last target
component. The ordered product determines the last component. -/
theorem cyclicTupleConjugacy : CyclicTupleConjugacyStatement.{u} := by
  intro G _ m a b
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let κ := ContinuousMulEquiv.refl (Fin (m + 1) → G)
  let shift := cyclicTupleShift G m
  let oneTwist := MonoidHom.id G
  have hshift (x : Fin (m + 1) → G) (i : Fin m) : κ (shift x) i.castSucc = κ x i.succ := by
    change x (finRotate (m + 1) i.castSucc) = x i.succ
    apply congrArg x
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
    rfl
  have hwrap (x : Fin (m + 1) → G) : κ (shift x) (Fin.last m) = oneTwist (κ x 0) := by
    change x (finRotate (m + 1) (Fin.last m)) = x 0
    rw [finRotate_last]
  have hprod (x : Fin (m + 1) → G) :
      (List.ofFn (twistedConj shift x a)).prod = (x 0)⁻¹ * (List.ofFn a).prod * x 0 :=
    orderedProduct_twistedConj κ shift oneTwist hshift hwrap a x
  change (∃ x, twistedConj shift x a = b) ↔ _
  rw [isConj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x 0)⁻¹, by rw [inv_inv, hprod]⟩
  · rintro ⟨g, hg⟩
    let C := cyclicProductAmbientChart κ a
    let x := C.symm (g⁻¹, Fin.init b)
    have hc : C x = (g⁻¹, Fin.init b) := C.apply_symm_apply _
    have hx₀ : x 0 = g⁻¹ := by
      have h := congrArg Prod.fst hc
      change (cyclicProductAmbientChart κ a x).1 = g⁻¹ at h
      rw [cyclicProductAmbientChart_fst] at h
      exact h
    have hp : Fin.init (twistedConj shift x a) = Fin.init b := by
      funext i
      have h := congrArg (fun y : G × (Fin m → G) => y.2 i) hc
      change (cyclicProductAmbientChart κ a x).2 i = b i.castSucc at h
      rw [cyclicProductAmbientChart_snd κ shift hshift] at h
      exact h
    have heq : (List.ofFn (twistedConj shift x a)).prod = (List.ofFn b).prod := by
      rw [hprod, hx₀, inv_inv, hg]
    rw [splitOrderedProduct_init_last (twistedConj shift x a),
      splitOrderedProduct_init_last b, hp] at heq
    have hlast := mul_left_cancel heq
    refine ⟨x, ?_⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact congrFun hp i

/-- Restricting the ordered product to a prescribed subset leaves all
the initial entries free. This counts the tuples in a twisted conjugacy
class that lie in a product of the same subgroup. -/
theorem card_cyclicTuples_of_product {G : Type u} [Group G] [Finite G] (m : ℕ)
    (P : G → Prop) :
    Nat.card {x : Fin (m + 1) → G // P (List.ofFn x).prod} =
      Nat.card {g : G // P g} * (Nat.card G) ^ m := by
  let e : {x : Fin (m + 1) → G // P (List.ofFn x).prod} ≃ {g : G // P g} × (Fin m → G) := {
    toFun x := (⟨(List.ofFn x.val).prod, x.property⟩, Fin.init x.val)
    invFun y := ⟨Fin.snoc y.2 ((List.ofFn y.2).prod⁻¹ * y.1.val), by
      rw [splitOrderedProduct_snoc, mul_inv_cancel_left]
      exact y.1.property⟩
    left_inv x := by
      apply Subtype.ext
      change Fin.snoc (Fin.init x.val) ((List.ofFn (Fin.init x.val)).prod⁻¹ *
        (List.ofFn x.val).prod) = x.val
      rw [splitOrderedProduct_init_last x.val, inv_mul_cancel_left, Fin.snoc_init_self]
    right_inv y := by
      apply Prod.ext
      · apply Subtype.ext
        change (List.ofFn (Fin.snoc y.2 ((List.ofFn y.2).prod⁻¹ * y.1.val))).prod = y.1.val
        rw [splitOrderedProduct_snoc, mul_inv_cancel_left]
      · change Fin.init (@Fin.snoc m (fun _ => G) y.2 _) = y.2
        exact Fin.init_snoc _ _ }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin]

end Langlands.BaseChange
