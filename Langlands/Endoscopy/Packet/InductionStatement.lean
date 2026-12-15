import Langlands.Endoscopy.Packet.Pairing
import Langlands.Endoscopy.ScalarComparisonProof
import Mathlib.Data.Fintype.Sigma

/-! # Occurrence counts and character expansions in packet induction

Finite statements extracted from AGIKMS Lemma 1.10.2, pp. 31–32.
-/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Packet

universe m g a b l p k t

/-- The list of constituents depends on the inducing class. Each occurrence
of that class contributes a separate copy of the list to the target. -/
structure InductionData {M : Type m} {G : Type g} {A : Type a} {B : Type b}
    [AddCommGroup A] [AddCommGroup B]
    (L : PairedPacket.{m,a,l} M A) (P : PairedPacket.{g,b,p} G B) where
  Summand : M → Type k
  [finiteSummand : ∀ x, Fintype (Summand x)]
  label : ∀ x, Summand x → G
  matchOcc : (Σ i : L.Occ, Summand (L.label i)) ≃ P.Occ
  preserves : ∀ j, P.label (matchOcc j) = label (L.label j.1) j.2

attribute [instance] InductionData.finiteSummand

namespace PairedPacket

variable {G : Type g} {B : Type b} [AddCommGroup B] (P : PairedPacket.{g,b,p} G B)

/-- Only the occurring classes are needed, even for infinite `G`. -/
def Support : Set G := Set.range P.label

instance : Fintype P.Support := Set.fintypeRange P.label

/-- The target class of an occurrence, viewed in the finite support. -/
def toSupport (i : P.Occ) : P.Support := ⟨P.label i, i, rfl⟩

end PairedPacket

namespace InductionData

variable {M : Type m} {G : Type g} {A : Type a} {B : Type b}
  [AddCommGroup A] [AddCommGroup B]
  {L : PairedPacket.{m,a,l} M A} {P : PairedPacket.{g,b,p} G B}
  (D : InductionData.{m,g,a,b,l,p,k} L P)

/-- Constituents counted separately for each Levi occurrence. -/
abbrev Occ := Σ i : L.Occ, D.Summand (L.label i)

/-- The class of an induced occurrence, using the label preservation law. -/
def constituent (j : D.Occ) : P.Support :=
  ⟨D.label (L.label j.1) j.2, D.matchOcc j, D.preserves j⟩

/-- `x` occurs in the Levi packet and induces a summand labelled by `s`. -/
def Induces (x : M) (s : G) : Prop :=
  x ∈ L.Support ∧ ∃ r, D.label x r = s

/-- Multiplicity one within each individual induction in the packet. -/
def MultiplicityFree : Prop := ∀ x ∈ L.Support, Function.Injective (D.label x)

/-- Different occurring classes have disjoint sets of constituents. -/
def Disjoint : Prop := ∀ x ∈ L.Support, ∀ y ∈ L.Support, x ≠ y →
  ∀ r u, D.label x r ≠ D.label y u

/-- Pull back a weight on inducing classes with marked summand to all copies. -/
def weight (c : ∀ x, D.Summand x → ℂ) (j : D.Occ) : ℂ := c (L.label j.1) j.2

/-- Evaluate at one representative. The counting statement specifies when
this computes the weight at every representative. -/
def scalar (c : ∀ x, D.Summand x → ℂ) (s : P.Support) : ℂ :=
  D.weight c (D.matchOcc.symm (show ∃ i, P.label i = s.val from s.property).choose)

end InductionData

namespace Induction
open ScalarComparison

/-- Uniqueness, multiplicity, the cardinality identity used by scalar comparison,
and independence of the representative for class-and-summand weights. -/
def CountingStatement : Prop :=
  ∀ {M : Type m} {G : Type g} {A : Type a} {B : Type b}
    [AddCommGroup A] [AddCommGroup B]
    {L : PairedPacket.{m,a,l} M A} {P : PairedPacket.{g,b,p} G B}
    (D : InductionData.{m,g,a,b,l,p,k} L P), D.MultiplicityFree → D.Disjoint →
    (∀ s : P.Support, ∃! x, D.Induces x s.val) ∧
    (∀ s x, D.Induces x s → P.multiplicity s = L.multiplicity x) ∧
    (∀ s : P.Support, Nat.card {i // P.toSupport i = s} =
      Nat.card {j // D.constituent j = s}) ∧
    (∀ c, D.weight c = D.scalar c ∘ D.constituent)

/-- The ECR side grouped by target class, retaining all pairing values. -/
def PairedExpansionStatement : Prop :=
  ∀ {G : Type g} {B : Type b} [AddCommGroup B] (P : PairedPacket.{g,b,p} G B)
    {Test : Type t} (d : ℂ) (Θ : P.Support → Test → ℂ) (u : B),
    expansion d Θ P.toSupport (fun i => P.pairing i u) =
      d • ∑ s : P.Support, P.fiberSum s.val u • Θ s

/-- The operator side grouped by target class, including the multiplicity. -/
def ScalarExpansionStatement : Prop :=
  ∀ {M : Type m} {G : Type g} {A : Type a} {B : Type b}
    [AddCommGroup A] [AddCommGroup B]
    {L : PairedPacket.{m,a,l} M A} {P : PairedPacket.{g,b,p} G B}
    (D : InductionData.{m,g,a,b,l,p,k} L P), D.MultiplicityFree → D.Disjoint →
    ∀ {Test : Type t} (d : ℂ) (Θ : P.Support → Test → ℂ) (c : ∀ x, D.Summand x → ℂ),
      expansion d Θ D.constituent (D.weight c) =
        d • ∑ s : P.Support, ((P.multiplicity s.val : ℂ) * D.scalar c s) • Θ s

/- Specialization to the finite comparison, conditional on the counting result.
The input `c` is shared by all copies of the same class and summand. -/
example (count : CountingStatement.{m,g,a,b,l,p,k})
    {M : Type m} {G : Type g} {A : Type a} {B : Type b}
    [AddCommGroup A] [AddCommGroup B]
    {L : PairedPacket.{m,a,l} M A} {P : PairedPacket.{g,b,p} G B}
    (D : InductionData.{m,g,a,b,l,p,k} L P) (hm : D.MultiplicityFree) (hd : D.Disjoint)
    {Test : Type t} (d : ℂ) (hd₀ : d ≠ 0) (Θ : P.Support → Test → ℂ)
    (hΘ : LinearIndependent ℂ Θ) (u : B) (hs : ∀ i, P.pairing i u = 1 ∨ P.pairing i u = -1)
    (c : ∀ x, D.Summand x → ℂ) (hc : ∀ j, ‖D.weight c j‖ = 1) :
    (expansion d Θ P.toSupport (fun i => P.pairing i u) =
      expansion d Θ D.constituent (D.weight c) ↔
      ∀ i, P.pairing i u = D.scalar c (P.toSupport i)) := by
  obtain ⟨_, _, hcard, hw⟩ := count D hm hd
  rw [hw c]
  exact scalarComparison d hd₀ Θ hΘ P.toSupport D.constituent hcard
    (fun i => P.pairing i u) hs (D.scalar c) (fun _ => hc _)

namespace Examples

/-- The nontrivial character of the single occurrence coordinate. -/
def sign : AddChar (A Unit) ℂ where
  toFun v := if v () = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' v w := by
    have h (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
    simp only [Pi.add_apply]
    rcases h (v ()) with hv | hv <;> rcases h (w ()) with hw | hw <;>
      simp [hv, hw, CharTwo.add_self_eq_zero]

/-- Both Levi occurrences have the unique label. -/
def levi : PairedPacket.{0,0,0} Unit (A Unit) where
  Occ := Bool
  label _ := ()
  pairing _ := 1

/-- The second coordinate is the target label. Pairings vary in each fibre. -/
def target : PairedPacket.{0,0,0} Bool (A Unit) where
  Occ := Σ _ : Bool, Bool
  label j := j.2
  pairing j := if j.1 then sign else 1

/-- One copy of each of two distinct summands for each inducing occurrence. -/
def twoCopies : InductionData.{0,0,0,0,0,0,0} levi target where
  Summand _ := Bool
  label _ := id
  matchOcc := Equiv.refl _
  preserves _ := rfl

private theorem free : twoCopies.MultiplicityFree := fun _ _ => Function.injective_id

private theorem disjoint : twoCopies.Disjoint := fun _ _ _ _ h =>
  (h (Subsingleton.elim _ _)).elim

example : ¬ levi.MultiplicityFree := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

example : ¬ target.ConstantOnFibers := by
  intro h
  have he := congrArg (fun χ : AddChar (A Unit) ℂ => χ (e ()))
    (h ⟨false, false⟩ ⟨true, false⟩ rfl)
  change (1 : ℂ) = (if e () () = 0 then 1 else -1) at he
  norm_num [e] at he

private theorem multiplicity (count : CountingStatement.{0,0,0,0,0,0,0}) (s : Bool) :
    target.multiplicity s = 2 := by
  let : DecidableEq Unit := fun _ _ => Classical.propDecidable _
  have hi : twoCopies.Induces () s := ⟨⟨false, rfl⟩, s, rfl⟩
  rw [(count twoCopies free disjoint).2.1 s () hi]
  rw [PairedPacket.multiplicity, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ?_).trans (show Nat.card Bool = 2 by simp)
  exact Equiv.subtypeUnivEquiv (p := fun i => levi.label i = ()) (fun _ => rfl)

private def fiber (s : Bool) : Bool ≃ target.Fiber s where
  toFun i := ⟨⟨i, s⟩, rfl⟩
  invFun i := i.val.1
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨⟨i, j⟩, h⟩
    change j = s at h
    subst j
    rfl

example (paired : PairedExpansionStatement.{0,0,0,t})
    {Test : Type t} (d : ℂ) (Θ : target.Support → Test → ℂ) :
    expansion d Θ target.toSupport (fun i => target.pairing i (e ())) = 0 := by
  let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
  have cancel (s : Bool) : target.fiberSum s (e ()) = 0 := by
    rw [PairedPacket.fiberSum, ← (fiber s).sum_comp, Fintype.sum_bool]
    change (if e () () = 0 then (1 : ℂ) else -1) + 1 = 0
    simp [e]
  rw [paired target d Θ (e ())]
  simp [cancel]

example (count : CountingStatement.{0,0,0,0,0,0,0})
    (scalar : ScalarExpansionStatement.{0,0,0,0,0,0,0,t})
    {Test : Type t} (d : ℂ) (Θ : target.Support → Test → ℂ) (c : Bool → ℂ) :
    expansion d Θ twoCopies.constituent (fun j => c j.2) =
      d • ∑ s : target.Support, (2 * c s.val) • Θ s := by
  have hc (s : target.Support) : twoCopies.scalar (fun _ => c) s = c s.val := by
    let j : twoCopies.Occ := ⟨false, s.val⟩
    have hj : twoCopies.constituent j = s := Subtype.ext rfl
    have hw := congrFun ((count twoCopies free disjoint).2.2.2 (fun _ => c)) j
    rw [Function.comp_apply, hj] at hw
    exact hw.symm
  simpa only [multiplicity count, Nat.cast_ofNat, hc] using!
    scalar twoCopies free disjoint d Θ (fun _ => c)

end Examples
end Induction
end Langlands.Endoscopy.Packet
