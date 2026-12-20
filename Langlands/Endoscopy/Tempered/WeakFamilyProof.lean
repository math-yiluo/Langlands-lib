import Langlands.Endoscopy.Tempered.WeakFamily

/-! # Detecting types and regular components in the generated family -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open NumberField Parameter Parameter.GlobalGL Real.RestrictedTrace

universe k u
namespace Spectrum
variable {P : Setting.{k,u}} {A : Spectrum P} {p : P.Lift} {v : InfinitePlace P.K}
  {i : Generator P} {a : Atom}

private theorem count_iso (B : A.Prescription) (hv : v ∈ P.V) (ha : A.Isolated v i a)
    (hf : P.InFamily p) : A.count p v a = (P.standard p).count i.val := by
  suffices ∀ s, Generated (C := P.C) P.seed s →
      ((localize (P.component v) s).bind (A.pieces v)).count a = s.count i.val from
    this _ hf.1
  intro s
  induction s using Multiset.induction_on with
  | empty => simp [localize]
  | @cons b s ih =>
    intro h
    let j : Generator P := ⟨b, h b (Multiset.mem_cons_self _ _)⟩
    have hs := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))
    have hj : (A.parts v j).count a = if i.val = b then 1 else 0 := by
      rw [Multiset.count_eq_of_nodup (B.distinct v hv j)]
      by_cases e : i.val = b
      · have he : j = i := Subtype.ext e.symm
        rw [he, ite_eq_left ha.1, ite_eq_left e]
      · have hne : a ∉ A.parts v j := fun hj => e (congrArg Subtype.val (ha.2 j hj).symm)
        rw [ite_eq_right hne, ite_eq_right e]
    rw [localize, Multiset.map_cons, Multiset.cons_bind, Multiset.count_add,
      Multiset.count_cons, add_comm]
    exact congrArg₂ (· + ·) hs hj

private theorem mark (B : A.Prescription) (h : P.series = .arthur) (hi : i.val.degree = 1) :
    ∃ v ∈ P.V, A.Isolated v i (.line true) := by
  obtain ⟨_, v, hv, he, hn⟩ := B.lines h i hi
  exact ⟨v, hv, by simp [he], fun j hj => by_contra fun ne => hn j ne hj⟩

private theorem detects (B : A.Prescription) (i : Generator P) :
    ∃ v ∈ P.V, ∃ a, A.Isolated v i a := by
  obtain ⟨v,hv⟩ := B.nonempty
  cases e : P.series with
  | arthur =>
    by_cases hi : i.val.degree = 1
    · obtain ⟨w,hw,ha⟩ := mark B e hi
      exact ⟨w,hw,_,ha⟩
    obtain ⟨n,hn⟩ := B.planes e v hv i hi
    exact ⟨v,hv,_,hn⟩
  | mok =>
    obtain ⟨n,hn⟩ := B.angular e v hv i
    exact ⟨v,hv,_,hn⟩

private theorem type_eq (B : A.Prescription) (R : A.ImageRules) (hp : P.InFamily p)
    (he : Elliptic P.C (P.standard p)) (hv : v ∈ P.V)
    {H : P.Local v} (hh : (P.localShape v H).Simple)
    {q : (P.fibre v H).Param} (hq : (P.fibre v H).represents q (P.atInfinity p v))
    (hi : i.val ∈ P.standard p) (ha : A.Isolated v i a) : A.sign i = A.target v H := by
  by_contra h
  have h₁ := R.opposite p hp v hv H hh q hq i a ha.1 h
  rw [count_iso B hv ha hp, Multiset.count_eq_one_of_mem he.1 hi] at h₁
  obtain ⟨d, hd⟩ := h₁
  omega

private theorem mok_b (B : A.Prescription) (R : A.ImageRules) (h : P.series = .mok)
    (hp : P.InFamily p) (he : Elliptic P.C (P.standard p)) (hv : v ∈ P.V) : P.Excludes p v := by
  rintro H ⟨hh,hc⟩ ⟨q,hq⟩
  have ht : ∀ i : Generator P, i.val ∈ P.standard p → A.sign i = A.target v H := by
    intro i hi
    obtain ⟨n,hn⟩ := B.angular h v hv i
    exact type_eq B R hp he hv hh hq hi hn
  obtain ⟨hs,heq⟩ := R.mok h p hp he _ ht v hv
  rw [h] at hc
  exact hc (R.localMok h v hv H _ hh hs heq.symm)

private theorem arthur_b (B : A.Prescription) (R : A.ImageRules) (h : P.series = .arthur)
    (hp : P.InFamily p) (he : Elliptic P.C (P.standard p)) : ∃ v ∈ P.V, P.Excludes p v := by
  have aux : ∃ v ∈ P.V, ∀ i : Generator P, i.val ∈ P.standard p → i.val.degree = 1 →
      ∃ j : Generator P, j.val ∈ P.standard p ∧ A.sign i = A.sign j ∧ A.Isolated v j (.line true) := by
    by_cases hl : ∃ i : Generator P, i.val ∈ P.standard p ∧ i.val.degree = 1
    · obtain ⟨j,hj,hd⟩ := hl
      obtain ⟨v,hv,ha⟩ := mark B h hd
      exact ⟨v,hv,fun i _ hi => ⟨j,hj,(B.lines h i hi).1.trans (B.lines h j hd).1.symm,ha⟩⟩
    obtain ⟨v,hv⟩ := B.nonempty
    exact ⟨v,hv,fun i hi hd => (hl ⟨i,hi,hd⟩).elim⟩
  obtain ⟨v,hv,hv'⟩ := aux
  refine ⟨v,hv,?_⟩
  rintro H ⟨hh,hc⟩ ⟨q,hq⟩
  have ht : ∀ i : Generator P, i.val ∈ P.standard p → A.sign i = A.target v H := by
    intro i hi
    by_cases hd : i.val.degree = 1
    · obtain ⟨j,hj,e,ha⟩ := hv' i hi hd
      exact e.trans (type_eq B R hp he hv hh hq hj ha)
    obtain ⟨n,hn⟩ := B.planes h v hv i hd
    exact type_eq B R hp he hv hh hq hi hn
  rw [h] at hc
  exact hc ((R.localArthur h v hv H hh).trans (R.arthur h p hp he _ ht).symm)

private theorem repeated (B : A.Prescription) (hp : P.InFamily p)
    (he : ¬ Elliptic P.C (P.standard p)) (M : A.Coordinates p) :
    ∃ i b, 2 ≤ M.mult i b := by
  by_contra hn
  apply he
  refine ⟨Multiset.nodup_iff_count_le_one.mpr ?_, fun b hb => B.fixed ⟨b,hp.1 b hb⟩⟩
  intro b
  by_cases hb : b ∈ P.standard p
  · let i : Generator P := ⟨b,hp.1 b hb⟩
    have h₁ : ¬ 2 ≤ M.mult i false := fun h => hn ⟨i,false,h⟩
    have h₂ : ¬ 2 ≤ M.mult i true := fun h => hn ⟨i,true,h⟩
    change (P.standard p).count i.val ≤ 1
    rw [← M.total]
    cases e : A.sign i with
    | false =>
      obtain ⟨d, hd⟩ := M.even i true (by simp [e])
      omega
    | true =>
      obtain ⟨d, hd⟩ := M.even i false (by simp [e])
      omega
  rw [Multiset.count_eq_zero_of_notMem hb]
  exact Nat.zero_le _

private theorem test_at {b : Bool} {m : ℕ} (Z : A.Axis p i b m) (hv : v ∈ P.V)
    (ha : A.Isolated v i a) : (P.diagram p).KernelTest v := by
  intro x hx hreg
  have hdet : ¬ (m = 2 ∧ A.sign i = b ∧ Z.det ((P.diagram p).globalMap.project x) ≠ 1) := by
    rintro ⟨hm,hb,hn⟩
    obtain ⟨d,hd⟩ := Z.read hm hb v hv a ha
    apply hn
    rw [← hd x, hx, map_one]
  let pos (n : ℕ) := Units.mk0 (n.succ : ℂ) (Nat.cast_ne_zero.mpr n.succ_ne_zero)
  have hi : Function.Injective pos := by
    intro a b e
    exact Nat.succ.inj (Nat.cast_injective (R := ℂ) (congrArg Units.val e))
  let : Infinite ℂˣ := Infinite.of_injective pos hi
  apply Set.infinite_range_of_injective Z.injective
  apply Set.Finite.subset hreg
  rintro _ ⟨t,rfl⟩
  exact (Z.action _ _).trans (ite_eq_right hdet)

private theorem no_single (B : A.Prescription) (h : P.SimpleMember p) : False := by
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp h.2.1
  have hs := B.smaller ⟨b,h.1.1 b (by simp [hb])⟩
  have hd := h.1.2
  simp only [hb, degree, Multiset.map_singleton, Multiset.sum_singleton] at hd
  exact hs.ne hd

end Spectrum

open Spectrum

theorem weakFamily : WeakFamilyStatement.{k,u} := by
  intro P A B R hc
  refine ⟨⟨B.nonempty, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h _ _ w _
    exact (B.complex h).isComplex w
  · exact fun _ h => (no_single B h).elim
  · intro p hp he _
    cases h : P.series with
    | arthur => exact arthur_b B R h hp he
    | mok =>
      obtain ⟨v,hv⟩ := B.nonempty
      exact ⟨v,hv,mok_b B R h hp he hv⟩
  · intro p hp hf he
    obtain ⟨M⟩ := hc p hp hf
    obtain ⟨i,b,hm⟩ := repeated B hp he M
    obtain ⟨v,hv,a,ha⟩ := detects B i
    exact ⟨v,hv,test_at (M.axes i b hm) hv ha⟩
  · exact fun h _ hp he _ hv => mok_b B R h hp he hv
  · intro h p hp hf he v hv
    obtain ⟨M⟩ := hc p hp hf
    obtain ⟨i,b,hm⟩ := repeated B hp he M
    obtain ⟨n,ha⟩ := B.angular h v hv i
    exact test_at (M.axes i b hm) hv ha

end Langlands.Endoscopy.Tempered.WeakGlobalization
