import Langlands.Endoscopy.Classification.BinaryPairing
import Langlands.Endoscopy.Classification.BinaryDoubleProof
import Langlands.Representation.Unitary.FiniteIndexOccurrence
import Langlands.Representation.Unitary.Twist

/-! # Extension signs from paired occurrences -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Aubert.Twisted Packet LocalGroup

universe g r i o
namespace BinaryPairing

variable {ι : Type i} [Fintype ι] (F : GoodFamily ι)
    (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
    (χ : H.identity.toSubgroup →* ℂˣ)

theorem pairing (hd : DoubleBlock F) :
    ∃ a : Bool ≃ AddChar F.Full ℂ, ∀ b c, a b (F.gen c) = reflectionSign b := by
  classical
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (hd.1.symm ▸ (by decide : 0 < 2))
  have hz : F.det (z ι) = 0 := by
    simp [GoodFamily.det, dimParity, z, hd.2.1, hd.1]
    decide
  let ε := parityCharacter.compAddMonoidHom (F.evenDet hz).toAddMonoidHom
  let a := fun b : Bool => if b then ε else (1 : AddChar F.Full ℂ)
  have ha (b : Bool) (d : ι) : a b (F.gen d) = reflectionSign b := by
    cases b
    · rfl
    · change parityCharacter (F.det (e d)) = -1
      simp [GoodFamily.det, dimParity, e, hd.2.1, parityCharacter]
  refine ⟨Equiv.ofBijective a ⟨?_, ?_⟩, ha⟩
  · intro b b' h
    have he := (ha b c).symm.trans ((congrArg (fun x : AddChar F.Full ℂ => x (F.gen c)) h).trans
      (ha b' c))
    cases b <;> cases b' <;> first | rfl | norm_num [reflectionSign] at he
  · intro σ
    obtain ⟨b,hb⟩ : ∃ b : Bool, reflectionSign b = σ (F.gen c) := by
      rcases GoodFamily.addChar_sign σ (F.gen c) with hp | hn
      · exact ⟨false, hp.symm⟩
      · exact ⟨true, hn.symm⟩
    refine ⟨b, F.addChar_ext (fun d => ?_)⟩
    rw [ha, hb, F.gen_eq (hd.2.2 c d)]

private theorem contains {j : H.Irr.{g,r}} {s : ℂ} (a : H.BinaryExtension D χ j s) :
    H.ContainsLine j χ := by
  obtain ⟨e⟩ := a.1
  exact ⟨e.symm 1, by simp, fun t => a.2.1 t _⟩

private theorem eigen {j : H.Irr.{g,r}} (hi : ∀ t, χ (D.conjugation t) = χ t)
    (h : H.ContainsLine j χ) :
    ∃ b : Bool, ∃ w : H.model j, w ≠ 0 ∧
      (∀ t : H.identity.toSubgroup, (H.model j).representation t.val w = (χ t : ℂ) • w) ∧
        (H.model j).representation D.ε w = reflectionSign b • w := by
  obtain ⟨v,hv,ht⟩ := h
  let ρ := (H.model j).representation
  by_cases hz : ρ D.ε v + v = 0
  · exact ⟨true, v, hv, ht, by rw [show reflectionSign true = -1 from rfl, neg_one_smul]
                               exact eq_neg_of_add_eq_zero_left hz⟩
  refine ⟨false, ρ D.ε v + v, hz, ?_, ?_⟩
  · intro t
    have he : t.val * D.ε = D.ε * (D.conjugation t).val := by
      rw [D.conjugation_apply, ← mul_assoc, D.mul_self_assoc]
    change ρ t.val (ρ D.ε v + v) = _
    rw [map_add, ← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
      show ρ _ v = _ from ht (D.conjugation t), hi, map_smul, show ρ _ v = _ from ht t, smul_add]
  · change ρ D.ε (ρ D.ε v + v) = (1 : ℂ) • _
    rw [map_add, D.epsilon_epsilon, one_smul, add_comm]

theorem classify (hi : ∀ t, χ (D.conjugation t) = χ t)
    (L : Bool → H.Irr.{g,r}) (hL : ∀ b, H.BinaryExtension D χ (L b) (reflectionSign b))
    {j : H.Irr.{g,r}} (h : H.ContainsLine j χ) : ∃ b, L b = j := by
  obtain ⟨b,v,hv,ht,he⟩ := eigen H D χ hi h
  obtain ⟨e⟩ := (hL b).1
  let f := e.toLinearMap.smulRight v
  let T : (H.model (L b)).representation.IntertwiningMap (H.model j).representation :=
    { toLinearMap := f
      isIntertwining' := fun g => LinearMap.ext fun w => by
        refine D.map_of_epsilon _ _ f (fun t z => ?_) (fun z => ?_) g w
        · rw [(hL b).2.1, map_smul]
          change (χ t : ℂ) • (e z • v) = (H.model j).representation _ (e z • v)
          rw [map_smul, ht, smul_comm]
        · rw [(hL b).2.2, map_smul]
          change reflectionSign b • (e z • v) = (H.model j).representation _ (e z • v)
          rw [map_smul, he, smul_comm] }
  have hn : T ≠ 0 := by
    intro hz
    have hy : T (e.symm 1) = 0 := by rw [hz]; rfl
    change e (e.symm 1) • v = 0 at hy
    rw [LinearEquiv.apply_symm_apply, one_smul] at hy
    exact hv hy
  have hl : (H.model (L b)).representation.IsIrreducible := (L b).val.exists_eq.choose_spec.1
  have hj : (H.model j).representation.IsIrreducible := j.val.exists_eq.choose_spec.1
  let u := T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hn)
  refine ⟨b, Subtype.ext ?_⟩
  exact (L b).val.exists_eq.choose_spec.2.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv (L b).val.exists_eq.choose_spec.1
      j.val.exists_eq.choose_spec.1).mpr ⟨u⟩ |>.trans j.val.exists_eq.choose_spec.2)

private def shift (k : Bool) : Equiv.Perm Bool where
  toFun b := k ^^ b
  invFun b := k ^^ b
  left_inv b := by cases k <;> cases b <;> rfl
  right_inv b := by cases k <;> cases b <;> rfl

private theorem shift_sign (k b : Bool) :
    reflectionSign k * reflectionSign b = reflectionSign (shift k b) := by
  cases k <;> cases b <;> simp [reflectionSign, shift]

private theorem compare_signs {J : Type o} (p q : J ≃ Bool) :
    ∃ k, ∀ j, reflectionSign k * reflectionSign (p j) = reflectionSign (q j) := by
  refine ⟨q (p.symm false), ?_⟩
  intro j
  rw [shift_sign]
  have h : q (p.symm false) ≠ q (p.symm true) := q.injective.ne (p.symm.injective.ne (by decide))
  have ht : ∀ b, shift (q (p.symm false)) b = q (p.symm b) := by
    intro c
    cases c <;> cases h₀ : q (p.symm false) <;> cases h₁ : q (p.symm true) <;>
      simp_all [shift]
  rw [ht, p.symm_apply_apply]

private theorem unitary {J : Type o} [Fintype J] (label : J → H.Irr.{g,r})
    (s : J → ℂ) (hd : H.BinaryDecomposition D χ label s)
    (hu : ∀ t, ‖(χ t : ℂ)‖ = 1) (j : J) : H.Unitary (label j) := by
  obtain ⟨d,-⟩ := hd
  let U := H.identity.toSubgroup
  have : U.FiniteIndex := D.finiteIndex
  let b : InvariantPositiveForm (Representation.trivial ℂ U ℂ) :=
    { toInnerProductCore := InnerProductSpace.toCore, invariant := fun _ _ _ => rfl }
  have h : IsUnitarizable ((characterRepresentation χ).coind U.subtype) :=
    ⟨finiteIndexCoinductionPositiveForm U (b.twist χ hu)⟩
  let T : (H.model (label j)).representation.IntertwiningMap
      ((characterRepresentation χ).coind U.subtype) :=
    { toLinearMap := (smoothVectors (Induction.equivariantAction U
        (characterRepresentation χ))).subtype ∘ₗ (d.inc j).toLinearMap
      isIntertwining' := fun x => LinearMap.ext fun v =>
        congrArg Subtype.val ((d.inc j).isIntertwining _ _ x v) }
  apply h.of_injective T
  intro v w he
  exact (d.retract j v).symm.trans ((congrArg (d.proj j) (Subtype.ext he)).trans (d.retract j w))

private theorem signed_of_index (ho : IsOpen (χ.ker : Set H.identity.toSubgroup))
    (hi : ∀ t, χ (D.conjugation t) = χ t) (P : PacketModel.{g,r,i,o} F H)
    (q : P.Occ ≃ Bool) (hP : ∀ j, H.BinaryExtension D χ (P.label j) (reflectionSign (q j)))
    (k : Bool) (hk : ∀ j c, reflectionSign k * P.pairing j (F.gen c) = reflectionSign (q j)) :
    Signed F H D χ P k := by
  intro c
  have he (j : P.Occ) :
      H.BinaryExtension D χ (P.label j) (reflectionSign k * P.pairing j (F.gen c)) := by
    rw [hk]
    exact hP j
  exact ⟨he, (binaryDouble.{g,r,o} H D χ ho hi).2 q _ _ (fun j => hk j c) he⟩

end BinaryPairing
open BinaryPairing

theorem binaryPairing : BinaryPairingStatement.{g,r,i,o} := by
  intro ι _ F hd H D χ ho hi
  obtain ⟨a,ha⟩ := pairing F hd
  obtain ⟨L,hL,he⟩ := (binaryDouble.{g,r,o} H D χ ho hi).1
  constructor
  · intro k
    let p : ULift.{o} Bool ≃ Bool := Equiv.ulift
    let q := p.trans (shift k)
    let Q : PacketModel.{g,r,i,o} F H :=
      { Occ := ULift.{o} Bool, label := fun j => L (q j), pairing := fun j => a (p j) }
    refine ⟨Q, ⟨hL.comp q.injective, a.bijective.comp p.bijective,
      fun j => contains H D χ (he (q j))⟩, ?_⟩
    apply signed_of_index F H D χ ho hi Q q (fun j => he (q j))
    intro j c
    change reflectionSign k * a (p j) (F.gen c) = _
    rw [ha, shift_sign]
    rfl
  · rintro P ⟨hm,hb,hl⟩
    choose q hq using fun j => classify H D χ hi L he (hl j)
    have hin : Function.Injective q := by
      intro j j' h
      exact hm ((hq j).symm.trans ((congrArg L h).trans (hq j')))
    let p := (Equiv.ofBijective P.pairing hb).trans a.symm
    let t : P.Occ ≃ Bool := Equiv.ofBijective q
      ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hin,Fintype.card_congr p⟩)
    obtain ⟨k,hk⟩ := compare_signs p t
    have hP (j : P.Occ) : H.BinaryExtension D χ (P.label j) (reflectionSign (t j)) := by
      rw [← hq]
      exact he (q j)
    have hsg : Signed F H D χ P k := by
      apply signed_of_index F H D χ ho hi P t hP
      intro j c
      have happ : a (p j) = P.pairing j := a.apply_symm_apply _
      rw [← happ, ha, hk]
    refine ⟨⟨k,hsg⟩, ?_⟩
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (hd.1.symm ▸ (by decide : 0 < 2))
    exact unitary H D χ P.label _ (hsg c).2

end Langlands.Endoscopy.Classification
