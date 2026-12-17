import Langlands.Endoscopy.GlobalPacket.Selection

/-! # Simultaneous duality and changes of normalization in packet selection -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter.GlobalGL Langlands.Endoscopy.GlobalPacket.Localization

universe u v w t r
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s t : Blocks c}

/-- Simultaneous duality matches actual cuspidal classes in the same rank. -/
def DualBlock (i j : Block (FixedClass c)) : Prop :=
  ∃ (m n : ℕ+) (μ ν : FixedClass c m),
    i = ⟨m,μ,n⟩ ∧ j = ⟨m,ν,n⟩ ∧ ν.val.IsContragredientOf μ.val

/-- Either the same parameter or a simultaneous dual matching. -/
structure Matching (s t : Blocks c) where
  index : s.Index ≃ t.Index
  blocks : (∀ i, (index i).val = i.val) ∨ (∀ i, DualBlock i.val (index i).val)

namespace Matching
variable (M : Matching s t)

def same (s : Blocks c) : Matching s s := ⟨Equiv.refl _, Or.inl (fun _ => rfl)⟩

theorem size (i : s.Index) : (M.index i).val.n = i.val.n ∧ (M.index i).val.degree = i.val.degree := by
  rcases M.blocks with h | h
  · rw [h]; exact ⟨rfl,rfl⟩
  obtain ⟨m,n,μ,ν,hi,hj,_⟩ := h i
  rw [hi,hj]
  exact ⟨rfl,rfl⟩

def vector : A s.Index ≃ A t.Index := Equiv.arrowCongr M.index (Equiv.refl _)

@[simp] theorem vector_apply (x : A s.Index) (i : s.Index) : M.vector x (M.index i) = x i := by
  change x (M.index.symm (M.index i)) = _
  rw [Equiv.symm_apply_apply]

theorem det_vector (x : A s.Index) : t.family.det (M.vector x) = s.family.det x := by
  change (∑ j : t.Index, M.vector x j * (j.val.degree : ZMod 2)) =
    ∑ i : s.Index, x i * (i.val.degree : ZMod 2)
  rw [← Equiv.sum_comp M.index]
  exact Finset.sum_congr rfl fun i _ => by rw [M.vector_apply, (M.size i).2]

include M in
theorem even_z (hz : s.family.det (z s.Index) = 0) : t.family.det (z t.Index) = 0 :=
  (M.det_vector (z s.Index)).trans hz

variable {V : Type w} {K : V → Type v} [∀ v, Fintype (K v)] {Irr : V → Type t}
  {J : V → Type*} [∀ v, Fintype (J v)] {Irr' : V → Type*}
  (D : ∀ v, Localization s (K v)) (D' : ∀ v, Localization t (J v))
  {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (D v).family.Full}
  {Q : ∀ v, PairedPacket (Irr' v) (D' v).family.Full}
  (π : Restricted P) (ρ : Restricted Q)

/-- Local comparison at the inverse component, with the product formula
for the change of Whittaker datum separated out. -/
def LocalComparison : Prop := ∀ x : A s.Index, ∃ a : V → ℂ,
  Function.HasFiniteMulSupport a ∧ (∏ᶠ v, a v) = 1 ∧
  ∀ v, π.localChar v ((D v).full (s.family.centralRelations.mkQ x)) =
    a v * ρ.localChar v (-((D' v).full (t.family.centralRelations.mkQ (M.vector x))))

theorem of_exact (hv : ∀ x : A s.Index, ∀ v,
    π.localChar v ((D v).full (s.family.centralRelations.mkQ x)) =
    ρ.localChar v (-((D' v).full (t.family.centralRelations.mkQ (M.vector x))))) :
    M.LocalComparison D D' π ρ := by
  intro x
  refine ⟨fun _ => 1, ?_, by simp, fun v => by rw [one_mul, hv]⟩
  simp [Function.HasFiniteMulSupport, Function.mulSupport]

private theorem inverse_eq {B : Type*} [AddCommGroup B] [Module (ZMod 2) B] (b : B) : -b = b := by
  apply neg_eq_of_add_eq_zero_left
  rw [← two_smul (R := ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

variable {D D' π ρ} {M}
  {R : PairFactors s} {T : PairFactors t} (h : R.Signs) (k : T.Signs)
  (hl : M.LocalComparison D D' π ρ)
  (fe : ∀ i j, i ≠ j → R.root i j * T.root (M.index i) (M.index j) = 1)

include hl in
theorem local_product (x : A s.Index) :
    pairing D π (s.family.centralRelations.mkQ x) =
    pairing D' ρ (t.family.centralRelations.mkQ (M.vector x)) := by
  obtain ⟨a,ha,hp,hv⟩ := hl x
  apply π.change_datum (fun v => (D v).full.toAddMonoidHom) ρ
    (fun v => (D' v).full.toAddMonoidHom) _ _ a ha hp
  intro v
  have hv' := hv v
  rw [inverse_eq] at hv'
  exact hv'

include h k hl fe

theorem test (x : A s.Index) :
    Test (R := R) D π x ↔ Test (R := T) D' ρ (M.vector x) := by
  rw [test_iff D π h, test_iff D' ρ k, local_product hl x,
    h.compare k M.index (fun i => (M.size i).1) fe x (M.vector x) (M.vector_apply x)]

theorem selected : Selected D π h ↔ Selected D' ρ k := by
  rw [selected_iff, selected_iff, M.vector.surjective.forall]
  exact forall_congr' (test h k hl fe)

theorem selectedSp : SelectedSp D π h ↔ SelectedSp D' ρ k := by
  rw [selectedSp_iff, selectedSp_iff]
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := M.vector.surjective y.val
    rw [← hx]
    exact (test h k hl fe x).mp (hs ⟨x, by
      change s.family.det x = 0
      rw [← M.det_vector, hx]; exact y.property⟩)
  · intro ht x
    exact (test h k hl fe x.val).mpr (ht ⟨M.vector x.val, (M.det_vector x.val).trans x.property⟩)

theorem selectedEven (hz : s.family.det (z s.Index) = 0) :
    SelectedEven D π h hz ↔ SelectedEven D' ρ k (M.even_z hz) := by
  rw [selectedEven_iff, selectedEven_iff, ← selectedSp_iff D π h, ← selectedSp_iff D' ρ k]
  exact selectedSp h k hl fe

omit hl fe k in
theorem same_parameter {Q' : ∀ v, PairedPacket (Irr' v) (D v).family.Full}
    (δ : Restricted Q')
    (hv : ∀ v, ∀ x : (D v).family.Full, π.localChar v x = δ.localChar v (-x)) :
    Selected D π h ↔ Selected D δ h := by
  apply selected h h ((same s).of_exact D D π δ (fun _ v => hv v _))
  intro i j hij
  exact (sq (R.root i j)).symm.trans (h.square i j hij)

end Matching
end Langlands.Endoscopy.GlobalPacket
