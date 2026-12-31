import Langlands.Endoscopy.Classification.ReflectedRows
import Langlands.Endoscopy.GenericIntertwining.ComponentRestriction
import Langlands.Representation.Clifford.Twist

/-! # The connected pieces of a determinant-invariant label -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o

namespace LocalGroup
variable {L : LocalGroup.{g}} {π : L.Irr.{g,r}}

/-- The component character acts on the full representation by a self-twist. -/
def SignInvariant (L : LocalGroup.{g}) (π : L.Irr.{g,r}) : Prop :=
  ∃ χ : L.X →* ℂˣ, (∀ z, (χ z : ℂ) = if z ∈ L.identity then 1 else -1) ∧
    Nonempty (((L.model π).representation).Equiv (twist χ (L.model π).representation))

variable (M : L.ConnectedMember π) (D : L.Reflection)

include D in
theorem ConnectedMember.proper_of_sign (hi : L.identity.toSubgroup.index = 2)
    (hπ : L.SignInvariant π) : ¬ Function.Surjective M.inc := by
  intro h
  obtain ⟨χ,hχ,⟨E⟩⟩ := hπ
  let ρ := (L.model π).representation
  let σ : Representation ℂ L.identity.toSubgroup (L.model π) :=
    ρ.comp L.identity.toSubgroup.subtype
  have hE (x : L.X) (v : L.model π) :
      E (ρ x v) = (if x ∈ L.identity then (1 : ℂ) else -1) • ρ x (E v) := by
    rw [← hχ]
    exact LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' x) v
  let A : σ.IntertwiningMap σ := {
    toLinearMap := E.toLinearEquiv.toLinearMap
    isIntertwining' := by
      intro x
      apply LinearMap.ext
      intro v
      have he := hE x v
      rw [ite_eq_left (show (x : L.X) ∈ L.identity from x.property), one_smul] at he
      exact he }
  have hn : L.identity.toSubgroup.Normal := Subgroup.normal_of_index_eq_two hi
  have hf : L.identity.toSubgroup.FiniteIndex := ⟨by omega⟩
  have ha := (Tempered.residualSplitting L.identity ρ π.property
    π.val.exists_eq.choose_spec.choose).1
  have hir := Clifford.isIrreducible_of_equiv (M.inc.ofBijective ⟨M.inj,h⟩) M.irr
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism σ ha hir A
  have scalar (v : L.model π) : E v = c • v :=
    congrArg (fun a : σ.IntertwiningMap σ => a v) hc
  obtain ⟨v,hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ π.val.exists_eq.choose_spec.choose
  have anti := hE D.ε v
  rw [ite_eq_right D.outside, neg_smul, one_smul] at anti
  have comm : E (ρ D.ε v) = ρ D.ε (E v) := by rw [scalar, scalar, map_smul]
  have zero : (2 : ℂ) • ρ D.ε (E v) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (comm.symm.trans anti)
  have hz := (smul_eq_zero.mp zero).resolve_left (by norm_num)
  apply hv
  apply E.toLinearEquiv.injective
  have hzero := congrArg (ρ D.ε) hz
  rw [← Module.End.mul_apply, ← map_mul, D.square, map_one, Module.End.one_apply,
    map_zero] at hzero
  exact hzero.trans (map_zero E.toLinearEquiv).symm

theorem ConnectedMember.pieces_of_sign (hi : L.identity.toSubgroup.index = 2)
    (hπ : L.SignInvariant π) :
    Tempered.ConjugatePieces L.identity.toSubgroup D.ε (L.model π).representation M.rep M.inc := by
  let ρ := (L.model π).representation
  let H := L.identity.toSubgroup
  have r : GenericIntertwining.Component.Reflection H D.ε :=
    ⟨D.square, D.outside, fun g hg => (Subgroup.mul_mem_iff_of_index_two hi).mpr
      (iff_of_false D.outside hg)⟩
  let j := M.inc.toLinearMap
  let S : Subrepresentation (ρ.comp H.subtype) := {
    toSubmodule := LinearMap.range j
    apply_mem_toSubmodule := by
      rintro x _ ⟨v,rfl⟩
      exact ⟨M.rep x v, LinearMap.congr_fun (M.inc.isIntertwining' x) v⟩ }
  have hb : S ≠ ⊥ := by
    obtain ⟨v,hv⟩ := FiniteIndexRestriction.exists_ne_zero M.rep M.irr
    intro he
    have h : j v ∈ S.toSubmodule := ⟨v,rfl⟩
    rw [he] at h
    exact hv (M.inj ((show j v = 0 from h).trans (map_zero j).symm))
  have ht : S ≠ ⊤ := by
    intro he
    apply M.proper_of_sign D hi hπ
    intro x
    show x ∈ S.toSubmodule
    rw [he]
    trivial
  have hh := r.pieces S π.val.exists_eq.choose_spec.choose hb ht
  let e := LinearEquiv.ofInjective j M.inj
  unfold Tempered.ConjugatePieces at hh
  have hc := hh.comp (e.bijective.prodMap e.bijective)
  exact hc

theorem ConnectedMember.moved_of_sign (hi : L.identity.toSubgroup.index = 2)
    (hπ : L.SignInvariant π) :
    ¬ Nonempty (M.rep.Equiv (M.rep.comp D.c.toMulEquiv.toMonoidHom)) :=
  M.moved D hi (M.pieces_of_sign D hi hπ)

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- If all local blocks have even dimension, the determinant rule fixes
the pairing and therefore fixes each occurrence when the pairing separates. -/
theorem EvenAction.signInvariant (ha : B.EvenAction x) (hk : x.G.kind = .evenO)
    (hd : ∀ i, Even ((B.P x).family.dim i)) (hinj : Function.Injective (B.packet x).pairing)
    (j : (B.packet x).Occ) : (B.group x).SignInvariant ((B.packet x).label j) := by
  obtain ⟨χ,d,hχ,he,⟨a⟩⟩ := ha (by rw [B.kind, B.group_eq, hk])
  have hdim (i) : ((B.P x).family.dim i : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr (hd i)
  have hfix : a.perm j = j := by
    apply hinj
    ext y
    obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
    have hz : (B.P x).family.det s = 0 := by simp [GoodFamily.det, dimParity, hdim]
    rw [a.weight, hz, AddChar.map_zero_eq_one, one_mul]
  have hl := a.label j
  rw [hfix] at hl
  have h := he ((B.packet x).label j)
  rw [← hl] at h
  exact ⟨χ,hχ,h⟩

end PacketTable
end Langlands.Endoscopy.Classification
