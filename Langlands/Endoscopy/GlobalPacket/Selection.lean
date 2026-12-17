import Langlands.Endoscopy.GlobalPacket.Epsilon
import Langlands.Endoscopy.GlobalPacket.Restricted

/-! # Selection in the restricted packet -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter.GlobalGL

universe u v w t r

variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} {R : PairFactors s}
  {V : Type w} {K : V → Type v} [∀ v, Fintype (K v)] {Irr : V → Type t}
  (D : ∀ v, Localization s (K v))
  {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (D v).family.Full} (π : Restricted P) (h : R.Signs)

open Langlands.Endoscopy.GlobalPacket.Localization

def Selected : Prop := pairing D π = h.epsilon

def SelectedSp : Prop :=
  (pairing D π).compAddMonoidHom s.family.spMap.toAddMonoidHom = h.epsilonSp

def SelectedEven (hz : s.family.det (z s.Index) = 0) : Prop :=
  (pairing D π).compAddMonoidHom (s.family.evenMap hz).toAddMonoidHom = h.epsilonEven hz

/-- Test entirely on vectors, with localization by replication. -/
def Test (x : A s.Index) : Prop :=
  (∏ᶠ v, π.localChar v ((D v).family.centralRelations.mkQ ((D v).replicate x))) =
    ∏ i with x i ≠ 0, ∏ j ∈ Finset.univ.erase i,
      R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ)

theorem test_iff (x : A s.Index) : Test (R := R) D π x ↔
    pairing D π (s.family.centralRelations.mkQ x) = h.epsilon (s.family.centralRelations.mkQ x) := by
  rw [pairing_apply, h.epsilon_formula]
  rfl

theorem selected_iff : Selected D π h ↔ ∀ x, Test (R := R) D π x := by
  constructor
  · intro he x
    rw [test_iff D π h, show pairing D π = _ from he]
  · intro hx
    unfold Selected
    ext y
    obtain ⟨x,rfl⟩ := s.family.centralRelations.mkQ_surjective y
    exact (test_iff D π h x).mp (hx x)

theorem selectedSp_iff : SelectedSp D π h ↔ ∀ x : s.family.plus, Test (R := R) D π x.val := by
  constructor
  · intro he x
    rw [test_iff D π h]
    exact DFunLike.congr_fun (show _ = h.epsilonSp from he)
      ((s.family.relations.comap s.family.plus.subtype).mkQ x)
  · intro hx
    unfold SelectedSp
    ext y
    obtain ⟨x,rfl⟩ := (s.family.relations.comap s.family.plus.subtype).mkQ_surjective y
    exact (test_iff D π h x.val).mp (hx x)

theorem selectedEven_iff (hz : s.family.det (z s.Index) = 0) :
    SelectedEven D π h hz ↔ ∀ x : s.family.plus, Test (R := R) D π x.val := by
  constructor
  · intro he x
    rw [test_iff D π h]
    exact DFunLike.congr_fun (show _ = h.epsilonEven hz from he)
      ((s.family.centralRelations.comap s.family.plus.subtype).mkQ x)
  · intro hx
    unfold SelectedEven
    ext y
    obtain ⟨x,rfl⟩ := (s.family.centralRelations.comap s.family.plus.subtype).mkQ_surjective y
    exact (test_iff D π h x.val).mp (hx x)

theorem selectedSp_full (hz : s.family.det (z s.Index) = 1) :
    SelectedSp D π h ↔ Selected D π h := by
  obtain ⟨e,he⟩ := spComparison s.family hz
  have hs : Function.Surjective s.family.spMap := by
    intro y
    exact ⟨e.symm y, (he _).symm.trans (e.apply_symm_apply y)⟩
  exact (AddChar.compAddMonoidHom_injective_left s.family.spMap.toAddMonoidHom hs).eq_iff

theorem selectedEven_local (hd : ∀ v, (D v).PairedRemainder) (hz : s.family.det (z s.Index) = 0) :
    SelectedEven D π h hz ↔ ∀ x : s.family.SOEven hz,
      (∏ᶠ v, π.localChar v ((D v).family.evenMap ((D v).even_z (hd v) hz)
        (diagonalEven D hd hz x v))) = h.epsilonEven hz x := by
  simp only [← pairing_even]
  exact DFunLike.ext_iff

theorem selectedSp_local (hd : ∀ v, (D v).PairedRemainder) :
    SelectedSp D π h ↔ ∀ x : s.family.Sp,
      (∏ᶠ v, π.localChar v ((D v).family.spMap (diagonalSp D hd x v))) = h.epsilonSp x := by
  simp only [← pairing_sp]
  exact DFunLike.ext_iff

/-- Each local row sees all the occurrences above the given global index. -/
def RowTest (a : ZMod 2) : Prop := ∀ i : s.Index,
  (∏ᶠ v, π.localChar v (∑ j with (D v).parent j = i, (D v).family.gen j)) =
    parityCharacter (a * (i.val.degree : ZMod 2)) *
      ∏ j ∈ Finset.univ.erase i, R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ)

theorem rowTest_iff (a : ZMod 2) : RowTest (R := R) D π a ↔ ∀ i : s.Index,
    pairing D π (s.family.gen i) =
      parityCharacter (a * (i.val.degree : ZMod 2)) * h.epsilon (s.family.gen i) := by
  unfold RowTest
  refine forall_congr' fun i => ?_
  rw [pairing_apply, h.epsilon_gen]
  change (∏ᶠ v, _) = _ ↔ (∏ᶠ v, π.localChar v ((D v).full (s.family.gen i))) = _
  simp only [full_gen]

/-- The full row test, and the single common determinant ambiguity upon
restriction to the connected even orthogonal quotient. -/
def SelectionTestStatement : Prop :=
  ∀ {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {R : PairFactors s}
    {V : Type w} {K : V → Type v} [∀ v, Fintype (K v)] {Irr : V → Type t}
    (D : ∀ v, Localization s (K v))
    {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (D v).family.Full} (π : Restricted P) (h : R.Signs),
    (Selected D π h ↔ RowTest (R := R) D π 0) ∧
    ∀ hz : s.family.det (z s.Index) = 0,
      SelectedEven D π h hz ↔ ∃ a, RowTest (R := R) D π a

end Langlands.Endoscopy.GlobalPacket
