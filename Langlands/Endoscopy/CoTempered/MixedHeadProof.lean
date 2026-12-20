import Langlands.Endoscopy.CoTempered.MixedHead

/-! # Character comparison for the non-tempered heads in AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a b
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x y z : Key K}
  {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {Z : Type b} {M : MixedBlocks Z} {F : Family B x y}
  (T : Comparison x y z D M F)

/-- ECR2 on each matching pair removes the shift and the component index. -/
private theorem supported (hecr : D.ECR2 y) (s : A (B.P y).I)
    (f : B.S.Test (B.P y).group) (hf : B.S.Support (B.P y) s f) :
    B.S.weightedValue (B.packet x) F.character ((B.P x).family.centralRelations.mkQ (T.erase s)) f =
      B.S.weightedValue (B.packet y) (fun π => Finsupp.single π 1)
        ((B.P y).family.centralRelations.mkQ s) f +
      B.S.weightedValue (B.packet z) (diagonal y z T.same)
        ((B.P z).family.centralRelations.mkQ (T.correct s)) f := by
  obtain ⟨n, t, h, hsum, hm, hc⟩ := T.matchTests s f hf
  rw [← sub_eq_iff_eq_add, hc, Finset.mul_sum, Spectrum.weightedValue_single]
  calc
    _ = ∑ l, ∑ j, B.sign y j s * B.S.theta (B.P y).group ((B.packet y).label j) (t l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hecr _ (t l) (hm l).1 (h l) (hm l).2, Spectrum.distribution_shift]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      exact congrArg (B.sign y j s * ·) (hsum ((B.packet y).label j)).symm

/-- The three weighted characters vanish on the complementary component. -/
private theorem all_tests (hecr : D.ECR2 y) (s : A (B.P y).I) (f : B.S.Test (B.P y).group) :
    B.S.weightedValue (B.packet x) F.character ((B.P x).family.centralRelations.mkQ (T.erase s)) f =
      B.S.weightedValue (B.packet y) (fun π => Finsupp.single π 1)
        ((B.P y).family.centralRelations.mkQ s) f +
      B.S.weightedValue (B.packet z) (diagonal y z T.same)
        ((B.P z).family.centralRelations.mkQ (T.correct s)) f := by
  by_cases he : B.C.kind (B.P y).group = .evenO
  · let U := T.even he
    let V := T.evenDiag he
    obtain ⟨f₁, f₂, h₁, h₂, ha⟩ := U.tests.split ((B.P y).family.det s) f
    have hx := U.left.vanish U.commutes (T.erase s) (f := f₂) (by rw [T.det]; exact h₂)
    have hy := U.right.vanish U.target.commutes_single s h₂
    have hz := V.left.vanish V.commutes (T.correct s) (f := f₂) (by rw [T.detDiag]; exact h₂)
    rw [B.S.weightedValue_add_test (B.packet x) _ _ ha,
      B.S.weightedValue_add_test (B.packet y) _ _ ha,
      B.S.weightedValue_add_test (B.packet z) _ _ ha, hx, hy, hz, add_zero, add_zero, add_zero]
    exact supported T hecr s f₁ (B.S.support_of_component h₁)
  · exact supported T hecr s f (fun e => (he e).elim)

/-- The identity of formal characters before choosing a coefficient. -/
private theorem formal (hind : B.Independent y) (hecr : D.ECR2 y) (s : A (B.P y).I) :
    ∑ j, B.sign x j (T.erase s) • F.character ((B.packet x).label j) =
      (∑ j, Finsupp.single ((B.packet y).label j) (B.sign y j s)) +
      ∑ j, Finsupp.single (identify y z T.same ((B.packet z).label j)) (B.sign z j (T.correct s)) := by
  apply B.S.realize_injective hind
  funext f
  rw [map_add, Pi.add_apply]
  have h := all_tests T hecr s f
  simp only [Spectrum.weightedValue_eq, diagonal, Finsupp.smul_single_one] at h
  exact h

/-- Specialize at zero, forget admissibility and descend the coefficients to integers. -/
private theorem integral (hp : B.Paired z) (hind : B.Independent y) (hecr : D.ECR2 y) :
    ∃ sign : (B.packet z).Occ → ℤ,
      (∀ j, (sign j : ℂ) = B.sign z j (M.correctionElement T.generator)) ∧
      (∑ j, (F.standard j).factors) =
        (∑ j, Finsupp.single ((B.packet y).label j).val (1 : ℤ)) +
        ∑ j, Finsupp.single (identify y z T.same ((B.packet z).label j)).val (sign j) := by
  have lift (j : (B.packet z).Occ) :
      ∃ m : ℤ, (m : ℂ) = B.sign z j (M.correctionElement T.generator) := by
    rcases hp.2 j (M.correctionElement T.generator) with h | h
    · exact ⟨1, by rw [Int.cast_one, h]⟩
    · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one, h]⟩
  choose sign hs using lift
  refine ⟨sign, hs, ?_⟩
  have h := formal T hind hecr 0
  simp only [T.at_zero, ← hs] at h
  simp only [PacketTable.sign, map_zero, AddChar.map_zero_eq_one, one_smul] at h
  have h' := congrArg (Finsupp.mapDomain (fun π : B.S.Irr (B.P y).group => π.val)) h
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    F.factors] at h'
  ext π
  apply Int.cast_injective (α := ℂ)
  simpa only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.mapRange_apply,
    Finsupp.single_apply, Int.cast_add, Int.cast_sum, apply_ite Int.cast, Int.cast_one,
    Int.cast_zero] using DFunLike.congr_fun h' π

/-- A coefficient of a weighted list of irreducibles is a sum over occurrences. -/
private theorem sum_fiber {I C : Type*} [AddCommGroup C] (P : PairedPacket I C)
    (c : C) (π : I) :
    (∑ j, Finsupp.single (P.label j) (P.pairing j c)) π = P.fiberSum π c := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun j => P.pairing j c)

/-- The value at zero counts occurrences. If it is one, a single occurrence
accounts for the whole sum at every component class. -/
private theorem unique_fiber {I C : Type*} [AddCommGroup C] (P : PairedPacket I C)
    (π : I) (hz : P.fiberSum π 0 = 1) :
    P.multiplicity π = 1 ∧ ∃ k, P.label k = π ∧ ∀ c, P.pairing k c = P.fiberSum π c := by
  have hc : Fintype.card (P.Fiber π) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    simpa [PairedPacket.fiberSum] using hz
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp hc
  refine ⟨hc, k.val, k.property, fun c => ?_⟩
  rw [PairedPacket.fiberSum, Fintype.sum_eq_single k]
  exact fun l hl => (hl (hk l)).elim

/-- Transport along the common ambient group preserves temperedness. -/
private theorem tempered_cast {G H : B.C.G} (e : G = H) (π : B.S.Irr G)
    (h : (B.Y.group G).Tempered π) :
    (B.Y.group H).Tempered (Equiv.cast (congrArg B.S.Irr e) π) := by
  cases e
  exact h

/-- At a head, the corresponding standard character has coefficient one and
all the other standard characters have coefficient zero. -/
private theorem head_entry (F : Family B x y) (j k : (B.packet x).Occ) :
    F.character ((B.packet x).label k) (F.quotient j) = if k = j then 1 else 0 := by
  rw [← Finsupp.mapDomain_apply_of_injective Subtype.val_injective, F.factors,
    Finsupp.mapRange_apply]
  split
  · subst k
    rw [F.once, Int.cast_one]
  · rename_i h
    have hzero : (F.standard k).factors (F.quotient j).val = 0 := by
      by_contra hn
      exact F.positive j (F.other k _ hn (fun e => h (F.distinct e).symm))
    rw [hzero, Int.cast_zero]

/-- No diagonal constituent contributes to a non-tempered head. -/
private theorem head_sum (ht : B.TemperedMembers z) (hind : B.Independent y) (hecr : D.ECR2 y)
    (j : (B.packet x).Occ) (s : A (B.P y).I) :
    (B.packet y).fiberSum (F.quotient j) ((B.P y).family.centralRelations.mkQ s) =
      B.sign x j (T.erase s) := by
  have hz (k : (B.packet z).Occ) :
      F.quotient j ≠ identify y z T.same ((B.packet z).label k) := by
    intro e
    apply F.positive j
    rw [e]
    exact tempered_cast (B := B) T.same _ (ht k)
  have h := DFunLike.congr_fun (formal T hind hecr s) (F.quotient j)
  rw [← sum_fiber]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_of_ne (hz _), Finset.sum_const_zero, add_zero] at h
  rw [Finsupp.finsetSum_apply]
  refine h.symm.trans ?_
  rw [Fintype.sum_eq_single j, head_entry F j j, ite_eq_left rfl, mul_one]
  intro k hk
  rw [head_entry F j k, ite_eq_right hk, mul_zero]

/-- At zero the head coefficient determines the multiplicity. At each
representative it gives the pairing of the unique occurrence. -/
private theorem occurrence (ht : B.TemperedMembers z) (hind : B.Independent y) (hecr : D.ECR2 y)
    (j : (B.packet x).Occ) :
    (B.packet y).multiplicity (F.quotient j) = 1 ∧
      ∃ k, (B.packet y).label k = F.quotient j ∧ ∀ s, B.sign y k s = B.sign x j (T.erase s) := by
  have h := head_sum T ht hind hecr j
  have h0 : (B.packet y).fiberSum (F.quotient j) 0 = 1 := by
    simpa only [PacketTable.sign, map_zero, AddChar.map_zero_eq_one] using h 0
  obtain ⟨hc, k, hk, hw⟩ := unique_fiber _ _ h0
  exact ⟨hc, k, hk, fun s => (hw _).trans (h s)⟩

end MixedHead

/-- Integral transfer with the diagonal correction and the pairing of every
non-tempered head, under the comparison hypotheses of the mixed packet. -/
theorem mixedHead : MixedHeadStatement.{u,v,w,i,g,r,o,a,b} := by
  intro W _ _ K B D x y z Z M F T ht hp hind hecr
  exact ⟨MixedHead.integral T hp hind hecr, MixedHead.occurrence T ht hind hecr⟩

end Langlands.Endoscopy.CoTempered
