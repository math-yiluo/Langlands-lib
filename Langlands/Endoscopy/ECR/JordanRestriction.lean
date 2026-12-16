import Langlands.Endoscopy.ECR.JordanCases

/-! # Restricting packet characters and changing the Jordan multiset -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SignOccurrence
open Langlands.Endoscopy.Parameter Packet
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    (X Y : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- An occurrence with no remaining paired part whose good blocks are indexed
by the specified surviving indices, with the indicated lengths. The character
agrees on the corresponding generators. -/
def Retains (keep : Finset X.param.I) (a : X.param.I → ℕ) : Prop :=
  Y.param.bad = 0 ∧ ∃ f : Y.param.I ↪ X.param.I, Finset.univ.map f = keep ∧
    ∀ j, Y.base j = X.base (f j) ∧ Y.length j = a (f j) ∧ Y.value j = X.value (f j)

/-- The Jordan entry with a prescribed length function. -/
def entry (a : X.param.I → ℕ) (j : X.param.I) : JordanEntry (IrreducibleBasis.{l,0} (weilSubgroup F E)) :=
  ⟨X.base j, a j, X.value j⟩

/-- Lower just the selected length by two. -/
def lower (j : X.param.I) : X.param.I → ℕ := Function.update X.length j (X.length j - 2)

theorem rows : X.data.rows = Finset.univ.val.map (X.entry X.length) := rfl

theorem paired_zero (h : X.param.bad = 0) : X.data.paired = 0 := by
  change (X.param.bad.bind R.classes).card = 0
  rw [h, Multiset.zero_bind, Multiset.card_zero]

variable {X Y} {keep : Finset X.param.I} {a : X.param.I → ℕ}

theorem Retains.rows (h : X.Retains Y keep a) : Y.data.rows = keep.val.map (X.entry a) := by
  obtain ⟨_,f,hf,he⟩ := h
  rw [Y.rows, ← hf, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, entry, (he j).1, (he j).2.1, (he j).2.2]

private theorem split_at {α β : Type*} {u : Finset α} {j : α} (hj : j ∈ u) (f : α → β) :
    u.val.map f = f j ::ₘ (u.erase j).val.map f := by
  rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (show j ∈ u.val from hj)]

private theorem expose (X : SignOccurrence R S) :
    X.data = ⟨X.data.paired, X.data.rows, X.data.sign⟩ := rfl

theorem Retains.paired (h : X.Retains Y Finset.univ X.length) (hb : X.param.bad ≠ 0)
    (hs : X.data.sign = (-1 : ℂ) ^ X.data.paired * Y.data.sign) : X.data.Step Y.data := by
  rw [expose X, expose Y, Y.paired_zero h.1, hs, h.rows, ← X.rows]
  simpa only [zero_add] using SignData.Step.paired 0 X.data.rows Y.data.sign _ (X.paired_pos hb)

theorem Retains.two {j k : X.param.I}
    (h : X.Retains Y ((Finset.univ.erase j).erase k) X.length)
    (hb : X.param.bad = 0) (hc : X.Compatible) (hne : j ≠ k)
    (he : X.base j = X.base k) (hv : X.value j = X.value k)
    (hs : X.data.sign = (-1 : ℂ) ^ ((X.length j + X.length k) / 2) * Y.data.sign) :
    X.data.Step Y.data := by
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  rw [expose X, expose Y, X.paired_zero hb, Y.paired_zero h.1, hs, h.rows, X.rows,
    split_at (Finset.mem_univ j), split_at hk]
  have hw : X.entry X.length k = ⟨X.base j, X.length k, X.value j⟩ := by rw [he,hv]; rfl
  rw [hw]
  exact SignData.Step.two _ _ _ _ _ _ _ (X.value_sq j) (X.length_pos j)
    (X.length_pos k) (hc.parity j k he)

theorem Retains.one {j : X.param.I} (h : X.Retains Y (Finset.univ.erase j) X.length)
    (hb : X.param.bad = 0) (he : Even (X.length j)) (hv : X.value j = 1)
    (hs : X.data.sign = (-1 : ℂ) ^ (X.length j / 2) * Y.data.sign) : X.data.Step Y.data := by
  rw [expose X, expose Y, X.paired_zero hb, Y.paired_zero h.1, hs, h.rows, X.rows,
    split_at (Finset.mem_univ j)]
  have hw : X.entry X.length j = ⟨X.base j, X.length j, 1⟩ := by simp only [entry,hv]
  rw [hw]
  exact SignData.Step.one _ _ _ _ _ (X.length_pos j) he

theorem Retains.shorten {j : X.param.I} (h : X.Retains Y Finset.univ (X.lower j))
    (hb : X.param.bad = 0) (hj : 2 < X.length j)
    (hs : X.data.sign = (-1 : ℂ) ^ (1 : ℕ) * Y.data.sign) : X.data.Step Y.data := by
  have he : (Finset.univ.erase j).val.map (X.entry (X.lower j)) =
      (Finset.univ.erase j).val.map (X.entry X.length) := by
    refine Multiset.map_congr rfl fun k hk => ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [entry, lower, Function.update_of_ne hne]
  rw [expose X, expose Y, X.paired_zero hb, Y.paired_zero h.1, hs, h.rows, X.rows,
    split_at (Finset.mem_univ j) (X.entry X.length),
    split_at (Finset.mem_univ j) (X.entry (X.lower j)), he]
  have hw : X.entry X.length j = ⟨X.base j, X.length j - 2 + 2, X.value j⟩ := by
    rw [Nat.sub_add_cancel hj.le]; rfl
  have hw' : X.entry (X.lower j) j = ⟨X.base j, X.length j - 2, X.value j⟩ := by
    simp only [entry,lower,Function.update_self]
  rw [hw,hw']
  exact SignData.Step.shorten _ _ _ _ _ _ (Nat.sub_pos_of_lt hj)

end Langlands.Endoscopy.ECR.SignOccurrence
