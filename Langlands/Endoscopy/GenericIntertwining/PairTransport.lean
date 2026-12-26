import Langlands.Endoscopy.GenericIntertwining.PairAssembly
import Langlands.Endoscopy.Parameter.SumGammaProof
import Langlands.Weil.Representation.DualClasses

/-! # Transport of Euler values from signed Weil–Deligne isomorphisms -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGamma
open Langlands.Endoscopy.LocalFactor
open InversionProduct SignedPermutation ClassicalTable

universe u v

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    (x : PairAssembly.{u,v} F E m)

def orient (A : Pair.{u,v} F E) (b : Bool) : Pair.{u,v} F E :=
  if b then WeilDeligneRepresentation.dual A else A

/-- The signed first and second grades of one block on the ground field. -/
def signedTensor (i : Index m) :=
  orient (PairMaximal.first F E (x.block i.1)).pair i.2

def signedSecond (i : Index m) := orient (x.block i.1).second.A i.2

/-- Sort the two distinct blocks. Reversing their order interchanges a
constituent with its dual. -/
def signedExchange (i j : Index m) (h : i.1 ≠ j.1) : Pair.{u,v} F E :=
  if hl : i.1 < j.1 then
    orient (PairExchange.first F E
      (x.pair ⟨(i.1, j.1), mem_pairs.mpr hl⟩ (i.2 ^^ j.2))).pair i.2
  else
    orient (PairExchange.first F E
      (x.pair ⟨(j.1, i.1), mem_pairs.mpr (lt_of_le_of_ne (le_of_not_gt hl) h.symm)⟩
        (j.2 ^^ i.2))).pair (!j.2)

private theorem induced_euler (L : InversionField F E)
    (Ψ : GeometricFrobenius F L.val) (A : RegularPair.{u,v} F L.val Ψ)
    (Φ : GeometricFrobenius F E) (b : Bool) :
    (↑(if b then (RegularPair.euler F L.val Ψ _ A.dual).value else
      (RegularPair.euler F L.val Ψ A.A A.regular).value) : ℂ) =
      pairL F E (orient (inducedPair F E L.val L.property A.A) b) Φ 1 := by
  have h := inducedPairFactors F E L.val L.property A.A A.cont Φ Ψ 1
  cases b
  · exact congrArg Inv.inv h.1.symm
  · exact congrArg Inv.inv h.2.1.symm

private theorem direct_euler (Ψ : GeometricFrobenius F E) (A : RegularPair.{u,v} F E Ψ)
    (Φ : GeometricFrobenius F E) (b : Bool) :
    (↑(if b then (RegularPair.euler F E Ψ _ A.dual).value else
      (RegularPair.euler F E Ψ A.A A.regular).value) : ℂ) =
      pairL F E (orient A.A b) Φ 1 := by
  have h (B : Pair.{u,v} F E) : pairDenominator F E B Ψ 1 = pairDenominator F E B Φ 1 := by
    rw [pairDenominator, WeilDeligne.kernelOperator_eq_of_coset B (inertia F E)
      (frobenius_coset F E Φ Ψ)]
    rfl
  cases b
  · exact congrArg Inv.inv (h A.A)
  · exact congrArg Inv.inv (h (WeilDeligneRepresentation.dual A.A))

theorem residual_value (Φ : GeometricFrobenius F E) (i : Index m) :
    (x.factors.table.D i : ℂ) =
      pairL F E (x.signedTensor i) Φ 1 * pairL F E (x.signedSecond i) Φ 1 := by
  rw [ClassicalTable.D, Units.val_mul]
  have ht := induced_euler (x.block i.1).L (x.block i.1).Ψ (x.block i.1).tensor Φ i.2
  have hs := direct_euler (x.block i.1).Φ (x.block i.1).second Φ i.2
  rcases i with ⟨i, _ | _⟩ <;> exact congrArg₂ (· * ·) ht hs

theorem exchange_value (Φ : GeometricFrobenius F E) (i j : Index m) (h : i.1 ≠ j.1) :
    (x.factors.table.W i j : ℂ) = pairL F E (x.signedExchange i j h) Φ 1 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change i ≠ j at h
  change ((x.factors.ordered (i,a) (j,b)).value : ℂ) = _
  rcases lt_or_gt_of_ne h with hij | hji
  · let Z := x.pair ⟨(i,j), mem_pairs.mpr hij⟩ (a ^^ b)
    have hz := induced_euler Z.L Z.Ψ Z.tensor Φ a
    simp only [SignedFactors.ordered, signedExchange, dite_eq_left hij]
    cases a <;> exact hz
  · let Z := x.pair ⟨(j,i), mem_pairs.mpr hji⟩ (b ^^ a)
    have hz := induced_euler Z.L Z.Ψ Z.tensor Φ (!b)
    simp only [SignedFactors.ordered, signedExchange, dite_eq_right hji.not_gt, dite_eq_left hji]
    cases b <;> exact hz

theorem act_ne (σ : SignedPermutation m) (i j : Index m) (h : i.1 ≠ j.1) :
    (σ.act i).1 ≠ (σ.act j).1 :=
  fun he => h (σ.perm.injective he)

/-- Parameter isomorphisms suffice for the transport in the signed product.
The exchanged tensors may originally have been defined over different fields. -/
theorem transport_of_equiv (σ : SignedPermutation m) (Φ : GeometricFrobenius F E)
    (hp : ∀ i j : Index m, ∀ h : i.1 < j.1,
      Nonempty (WeilDeligneRepresentation.Equiv
        (x.signedExchange (σ.act i) (σ.act j) (act_ne σ i j h.ne)) (x.signedExchange i j h.ne)))
    (ht : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv (x.signedTensor (σ.act i)) (x.signedTensor i)))
    (hs : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv (x.signedSecond (σ.act i)) (x.signedSecond i))) :
    x.Transport σ := by
  constructor
  · intro i j hij a b
    obtain ⟨e⟩ := hp (i,a) (j,b) hij
    apply Units.ext
    rw [x.exchange_value Φ _ _ (act_ne σ (i,a) (j,b) hij.ne),
      x.exchange_value Φ (i,a) (j,b) hij.ne, Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E e]
  · intro i
    obtain ⟨e⟩ := ht i
    obtain ⟨e'⟩ := hs i
    apply Units.ext
    rw [x.residual_value Φ, x.residual_value Φ,
      Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E e,
      Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E e']

open WeilDeligneRepresentation

/-- Reversing a sign dualizes the parameter, including when the parameter
was already dual. Both monodromy minus signs cancel under bidual evaluation. -/
def orient_neg (A : Pair.{u,v} F E) (b : Bool) :
    WeilDeligneRepresentation.Equiv (orient A (!b)) (dual (orient A b)) := by
  cases b
  · exact WeilDeligneRepresentation.Equiv.refl _
  · refine ⟨FiniteRepresentation.dualDualEquiv A.toFiniteRepresentation, ?_⟩
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro l
    change Module.Dual ℂ A at l
    change l (A.monodromy v) = -(-l (A.monodromy v))
    rw [neg_neg]

def opposite (i : Index m) : Index m := (i.1, !i.2)

theorem opposite_act (σ : SignedPermutation m) (i : Index m) :
    σ.act (opposite i) = opposite (σ.act i) := by
  simp only [act, opposite]
  cases σ.neg i.1 <;> cases i.2 <;> rfl

theorem exchange_opposite (i j : Index m) (h : i.1 ≠ j.1) :
    Nonempty (WeilDeligneRepresentation.Equiv
      (x.signedExchange (opposite i) (opposite j) h) (dual (x.signedExchange i j h))) := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change i ≠ j at h
  unfold opposite
  rcases lt_or_gt_of_ne h with hij | hji
  · simp only [signedExchange, dite_eq_left hij]
    have e : ((!a) ^^ (!b)) = (a ^^ b) := by cases a <;> cases b <;> rfl
    rw [e]
    exact ⟨orient_neg _ a⟩
  · simp only [signedExchange, dite_eq_right hji.not_gt]
    have e : ((!b) ^^ (!a)) = (b ^^ a) := by cases a <;> cases b <;> rfl
    rw [e]
    exact ⟨orient_neg _ (!b)⟩

private theorem extend_sign (A : Index m → Pair.{u,v} F E)
    (h : ∀ i, WeilDeligneRepresentation.Equiv (A (opposite i)) (dual (A i)))
    (σ : SignedPermutation m)
    (e : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv (A (σ.act (i,false))) (A (i,false))))
    (i : Index m) : Nonempty (WeilDeligneRepresentation.Equiv (A (σ.act i)) (A i)) := by
  rcases i with ⟨i, _ | _⟩
  · exact e i
  · obtain ⟨f⟩ := e i
    change Nonempty (WeilDeligneRepresentation.Equiv
      (A (σ.act (opposite (i,false)))) (A (opposite (i,false))))
    rw [opposite_act]
    exact ⟨((h _).trans (WeilDeligneRepresentation.dualEquiv f).symm).trans (h _).symm⟩

/-- Only the positive orientations require parameter comparisons. -/
theorem transport_of_positive (σ : SignedPermutation m) (Φ : GeometricFrobenius F E)
    (hp : ∀ i j : Fin m, ∀ h : i < j, ∀ b : Bool,
      Nonempty (WeilDeligneRepresentation.Equiv
        (x.signedExchange (σ.act (i,false)) (σ.act (j,b)) (act_ne σ (i,false) (j,b) h.ne))
        (x.signedExchange (i,false) (j,b) h.ne)))
    (ht : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv
      (x.signedTensor (σ.act (i,false))) (x.signedTensor (i,false))))
    (hs : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv
      (x.signedSecond (σ.act (i,false))) (x.signedSecond (i,false)))) :
    x.Transport σ := by
  refine x.transport_of_equiv σ Φ ?_
    (extend_sign x.signedTensor (fun i => orient_neg _ i.2) σ ht)
    (extend_sign x.signedSecond (fun i => orient_neg _ i.2) σ hs)
  rintro ⟨i, _ | _⟩ ⟨j,b⟩ h
  · exact hp i j h b
  · obtain ⟨f⟩ := hp i j h (!b)
    obtain ⟨e⟩ := x.exchange_opposite (i,false) (j,!b) h.ne
    obtain ⟨e'⟩ := x.exchange_opposite (σ.act (i,false)) (σ.act (j,!b))
      (act_ne σ (i,false) (j,!b) h.ne)
    have eq := ((e'.trans (WeilDeligneRepresentation.dualEquiv f).symm).trans e.symm)
    have ha : opposite (i,false) = (i,true) := rfl
    have hb : opposite (j,!b) = (j,b) := by cases b <;> rfl
    exact ⟨by simpa only [← opposite_act, ha, hb] using eq⟩

end PairAssembly
end Langlands.Endoscopy.GenericIntertwining
