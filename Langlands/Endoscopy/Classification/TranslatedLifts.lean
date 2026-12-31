import Langlands.Endoscopy.Classification.ComponentAverages
import Langlands.Endoscopy.Classification.LateStableEvaluation

/-! # Proper partitions on the translated component sum -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Late
open Langlands.Global GlobalPacket GlobalPacket.Exhaustion Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe e u b m n

variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c)

def partDegree (t : A s.Index) (p : ZMod 2) : ℕ :=
  ∑ i : s.Index, if t i = p then i.val.degree else 0

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  exact h x

theorem partDegree_sum (t : A s.Index) :
    partDegree s t 0 + partDegree s t 1 = Parameter.GlobalGL.degree s.sum := by
  unfold partDegree
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Finset.sum_attach s.support (fun i => i.degree))
  change (∑ i : s.Index, _) = ∑ i : s.Index, i.val.degree
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (t i) with h | h <;> simp [h]

theorem partDegree_det (t : A s.Index) : (partDegree s t 1 : ZMod 2) = s.family.det t := by
  change (↑(∑ i : s.Index, if t i = 1 then i.val.degree else 0) : ZMod 2) =
    ∑ i : s.Index, t i * (i.val.degree : ZMod 2)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (t i) with h | h <;> simp [h]

variable {Q : Type u} (G : Index Q)

/-- An odd-degree block translates the determinant kernel to partitions
whose two sides are both odd and strictly smaller than the ambient degree. -/
theorem translated_degrees (deg : Parameter.GlobalGL.degree s.sum = G.degree)
    (he : G.kind = .evenO) (i : s.Index) (hi : Odd i.val.degree)
    (y : components s G.kind) (t : A s.Index)
    (ht : s.family.centralRelations.mkQ t = s.family.gen i + y.val) :
    ∀ p, Odd (partDegree s t p) ∧ partDegree s t p < G.degree := by
  have hd : s.family.det t ≠ 0 := by
    intro hz
    apply odd_outside s G deg he i hi
    have hmem : s.family.gen i + y.val ∈ components s G.kind := by
      rw [← ht, he]
      exact ⟨t,hz,rfl⟩
    have h := (components s G.kind).sub_mem hmem y.property
    rw [add_sub_cancel_right, he] at h
    exact h
  have h1 : Odd (partDegree s t 1) := ZMod.natCast_eq_one_iff_odd.mp
    ((partDegree_det s t).trans ((bit_cases _).resolve_left hd))
  have hsum := (partDegree_sum s t).trans deg
  have hG : Even G.degree := by cases G <;> simp [Index.kind, Index.degree] at he ⊢
  have h0 : Odd (partDegree s t 0) := by
    rw [← hsum, Nat.even_add] at hG
    exact Nat.not_even_iff_odd.mp fun h => Nat.not_even_iff_odd.mpr h1 (hG.mp h)
  have hp := h0.pos
  have hq := h1.pos
  intro p
  rcases bit_cases p with rfl | rfl
  · exact ⟨h0,by omega⟩
  · exact ⟨h1,by omega⟩

/-- Lift orbits parametrized by a translate of the connected subgroup. -/
structure TranslatedLifts (i : s.Index) (J : Type b) where
  orbits : EllipticOrbits.{m,n} J (Fin (orbitCount s G.kind)) (components s G.kind)
  vector : ∀ j, orbits.Lift j → A s.Index
  represents : ∀ j p, s.family.centralRelations.mkQ (vector j p) =
    s.family.gen i + (orbits.element j p).val

namespace TranslatedLifts
variable {s G} {i : s.Index} {J : Type b} (L : TranslatedLifts.{e,u,b,m,n} s G i J)

theorem proper (deg : Parameter.GlobalGL.degree s.sum = G.degree) (he : G.kind = .evenO)
    (hi : Odd i.val.degree) (j) (p : L.orbits.Lift j) (a : ZMod 2) :
    Odd (partDegree s (L.vector j p) a) ∧ partDegree s (L.vector j p) a < G.degree :=
  translated_degrees s G deg he i hi _ _ (L.represents j p) a

/-- Use the split sign on the full quotient. The auxiliary index with
subgroup top reads the identity for an arbitrary full element. -/
theorem regroup [Fintype J] (sign : LateSplitSignStatement.{e}) (R : PairFactors s)
    (h : R.Signs) (ho : OddPairs R) (F : s.family.Full → ℂ) :
    ∑ j, L.orbits.weight j * ∑ p : L.orbits.Lift j, (L.orbits.parts j p : ℂ)⁻¹ *
      (parityCharacter (splitParity R (L.vector j p)) *
        F (s.family.gen i + (L.orbits.element j p).val)) =
    cosetValue s G.kind (fun y => h.epsilon ((arthur s G.kind).val + y) * F y) (s.family.gen i) := by
  let _ := Fintype.ofFinite (components s G.kind)
  let V := fun y : components s G.kind =>
    h.epsilon ((arthur s G.kind).val + (s.family.gen i + y.val)) * F (s.family.gen i + y.val)
  refine Eq.trans ?_ ((L.orbits.regroup V).trans ?_)
  · refine Finset.sum_congr rfl fun j _ => congrArg (HMul.hMul (L.orbits.weight j)) ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs := sign R h ho .unitary
      ⟨s.family.gen i + (L.orbits.element j p).val, Submodule.mem_top⟩ _ (L.represents j p)
    rw [hs]
    rfl
  · simp only [cosetValue, Slice.scalar, Fintype.card_fin, Nat.card_eq_fintype_card, mul_assoc, V]

end TranslatedLifts
end Langlands.Endoscopy.Classification.Late
