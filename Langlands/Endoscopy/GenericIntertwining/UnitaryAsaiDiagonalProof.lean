import Langlands.Endoscopy.GenericIntertwining.UnitaryAsaiDiagonal
import Langlands.Endoscopy.GenericIntertwining.UnitaryTensorDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.PadicSignedArtinProof

/-! # Tensor induction on the unitary root square -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ClassicalFold Parameter ArtinBlocks
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open ClassicalReflection.Tower
open ClassicalReflection (Sq flatten)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open SplitBC (Family size)
open EvenOrthogonal (Cuts)
open scoped Classical

universe u v
namespace UnitaryBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {D : Extension F}

/-- A quadratic character whose kernel is the subgroup of the quadratic field
takes the value `-1` at `w` when `w⁻¹` lies outside that subgroup. -/
lemma outside_sign {η : base F →ₜ* ℂˣ} (hη : η ^ 2 = 1) (hk : ∀ x, η x = 1 ↔ x ∈ sub F D)
    {w : base F} (hw : w⁻¹ ∉ sub F D) : (η w : ℂ) = -1 := by
  have hs : (η w : ℂ) ^ 2 = 1 := by
    have he := congrArg (fun f : base F →ₜ* ℂˣ => (f w : ℂ)) hη
    simpa [pow_two] using he
  exact (sq_eq_one_iff.mp hs).resolve_left fun h => hw ((sub F D).inv_mem ((hk w).mp (Units.ext h)))

namespace Pure

variable {b : Family} {n : ℕ} {c : Cuts n} {ι : Type} [LinearOrder ι]

private def tag (L : Levi .linear n) (a : ι × ι) : Bool :=
  if a.2 < a.1 then !(decide (OddUnitary L)) else decide (OddUnitary L)

private lemma tags {L : Levi .linear n} {β : Weight n} (f : ι × ι ≃ ↥(lines L β))
    (h : ∀ i j, (f (j,i)).val = L.galois.act (f (i,j)).val) :
    DiagramSigns L β (fun z => tag L (f.symm z)) := by
  let σ (z : ↥(lines L β)) := f (f.symm z).swap
  have hs (i j : ι) : σ (f (i,j)) = f (j,i) := by simp [σ]
  refine ⟨σ,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective z
    simp [σ]
  · intro z
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective z
    rw [hs,h]
  · intro z hz
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective z
    rw [hs] at hz ⊢
    rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact hz rfl) with hlt | hlt <;>
      simp [tag,hlt,not_lt_of_ge hlt.le]
  · intro z hz
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective z
    rw [hs] at hz
    obtain rfl := (Prod.mk.inj (f.injective hz)).1
    simp [tag]

private lemma parity (b : Family) {n : ℕ} (c : Cuts n) :
    -(ClassicalReflection.Unitary.pinned (size b (n - c.last))).ε =
      if OddUnitary (Unitary.level b c) then (-1 : ℂ) else 1 := by
  have h : OddUnitary (Unitary.level b c) ↔ size b n % 2 = 1 :=
    ⟨fun h => h.2.1,fun h => ⟨rfl,h,fun _ _ => rfl⟩⟩
  rw [if_congr h rfl rfl]
  change -((-1 : ℂ) ^ (size b (n - c.last) + 1)) = _
  cases b <;> simp [size,pow_succ,pow_mul]

private lemma sign {η : base F →ₜ* ℂˣ} {w : base F} (hn : (η w : ℂ) = -1) (i j : ι) :
    (SignedOrbit.character η (tag (Unitary.level b c) (i,j)) w : ℂ) =
      if j < i then -(-(ClassicalReflection.Unitary.pinned (size b (n - c.last))).ε)
      else -(ClassicalReflection.Unitary.pinned (size b (n - c.last))).ε := by
  rw [parity b c]
  by_cases h : OddUnitary (Unitary.level b c) <;> by_cases he : j < i <;>
    simp [tag,h,he,SignedOrbit.character,hn]

variable {s x : base F} {r m : ℕ}

omit [LinearOrder ι] in
private lemma inside_tensor (hd : Module.finrank F.Carrier D.field = 2) (hs : s ∉ sub F D)
    (φ : LRep .nonarchimedean (weilSubgroup F D) m) (hx : x ∈ sub F D)
    (hc : s * x * s⁻¹ ∈ sub F D) (u v : ι → ℂ)
    (ha : IndexedDiagonal (φ.val (inside F D x hx,1)) u)
    (hb : IndexedDiagonal (φ.val (inside F D (s * x * s⁻¹) hc,1)) v) :
    IndexedDiagonal ((asaiL r hd s hs φ).val (x,1)) (fun a : ι × ι => u a.1 * v a.2) := by
  refine (unitaryTensorDiagonal _ _ _).1 ?_ u v ha hb
  intro Z
  rw [← asaiL_act]
  unfold ClassicalReflection.Unitary.asai
  rw [dite_eq_left (show (x,(1 : SL₂)) ∈ langlands F D from hx)]
  have he (hp) : project F D ⟨(s,(1:SL₂)) * (x,1) * (s,1)⁻¹,hp⟩ =
      (inside F D (s * x * s⁻¹) hc,1) := by
    apply Prod.ext
    · rfl
    · change (1:SL₂) * 1 * 1⁻¹ = 1
      simp
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  rfl

set_option maxHeartbeats 600000 in
private lemma outside_tensor (hd : Module.finrank F.Carrier D.field = 2) (hs : s ∉ sub F D)
    (φ : LRep .nonarchimedean (weilSubgroup F D) m) (hx : x ∉ sub F D)
    (h₂ : x ^ 2 ∈ sub F D) (t : ι → ℂˣ)
    (h : IndexedDiagonal (φ.val (inside F D (x ^ 2) h₂,1)) (fun i => (t i : ℂ) ^ 2)) :
    IndexedDiagonal ((asaiL r hd s hs φ).val (x,1)) (fun a : ι × ι =>
      (t a.1 : ℂ) * (t a.2 : ℂ) * (if a.2 < a.1 then -(-(ClassicalReflection.Unitary.pinned r).ε)
        else -(ClassicalReflection.Unitary.pinned r).ε)) := by
  have hi := (index_sub F D).trans hd
  have hx' : (x,(1:SL₂)) ∉ langlands F D := hx
  let a : langlands F D := ⟨(x,1) * (s,1)⁻¹,by simp [Subgroup.mul_mem_iff_of_index_two hi,hx,hs]⟩
  let b' : langlands F D := ⟨(s,1) * (x,1),by simp [Subgroup.mul_mem_iff_of_index_two hi,hx,hs]⟩
  let g := φ.val.comp (project F D)
  have hab : a * b' = ⟨(x^2,1),by change x^2 ∈ sub F D; exact h₂⟩ := by
    apply Subtype.ext
    change (x,(1:SL₂)) * (s,1)⁻¹ * ((s,1) * (x,1)) = (x^2,1)
    rw [← mul_assoc,inv_mul_cancel_right,pow_two]
    simp
  refine (unitaryTensorDiagonal (g a) (g b') _).2 (-(ClassicalReflection.Unitary.pinned r).ε) ?_ t ?_
  · intro Z
    rw [← asaiL_act]
    unfold ClassicalReflection.Unitary.asai
    rw [dite_eq_right hx']
  · rw [← map_mul,hab]
    exact h

end Pure
end UnitaryBlocks
open UnitaryBlocks UnitaryBlocks.Pure

set_option maxHeartbeats 600000 in
theorem unitaryAsaiDiagonal : UnitaryAsaiDiagonalStatement.{u,v} := by
  intro p hp F D hd s hs e w hw η hη hk b n c X t ht χ hχ β hlabels P he
  obtain ⟨f,hf,hσ⟩ := hlabels
  let I := ↥(fiber (Unitary.level b c) χ)
  let mark := fun z => tag (Unitary.level b c) (f.symm z)
  refine ⟨mark,tags f hσ,padicSignedArtin F e (baseExtension F) w hw _ P he _ _ ?_⟩
  have hi := (index_sub F D).trans hd
  by_cases hx : w⁻¹ ∈ sub F D
  · have hc : s * w⁻¹ * s⁻¹ ∈ sub F D := by simp [Subgroup.mul_mem_iff_of_index_two hi,hx,hs]
    obtain ⟨ha,hb⟩ := ht.1 hx hc
    obtain ⟨g,C,U,hC,hU,hg⟩ := inside_tensor (r := size b (n - c.last)) hd hs (X χ).2 hx hc _ _
      (ha χ hχ) (hb χ hχ)
    refine ⟨g.trans f,C,U,hC,hU,?_⟩
    intro j
    have hηw := (hk w).mpr ((sub F D).inv_mem_iff.mp hx)
    have hone (a : Bool) : (SignedOrbit.character η a w : ℂ) = 1 := by
      cases a <;> simp [SignedOrbit.character,hηw]
    simp only [hg,Equiv.trans_apply,hone,mul_one]
    generalize g j = a
    obtain ⟨i,k⟩ := a
    rw [hf,sub_eq_add_neg,map_add,toMul_add,Units.val_mul]
  · have h₂ : (w⁻¹) ^ 2 ∈ sub F D := by simp [pow_two,Subgroup.mul_mem_iff_of_index_two hi]
    obtain ⟨hr,ha⟩ := ht.2 hx
    let u : I → ℂˣ := fun j => (t (axis j.val)).toMul
    have hdiag : IndexedDiagonal ((X χ).2.val (inside F D ((w⁻¹)^2) h₂,1))
        (fun i => (u i : ℂ) ^ 2) := by
      simpa only [u,map_sub,hr,sub_neg_eq_add,toMul_add,Units.val_mul,pow_two] using ha h₂ χ hχ
    obtain ⟨g,C,U,hC,hU,hg⟩ := outside_tensor (r := size b (n - c.last)) hd hs (X χ).2 hx h₂ u hdiag
    refine ⟨g.trans f,C,U,hC,hU,?_⟩
    intro j
    simp only [hg,Equiv.trans_apply,mark,Equiv.symm_apply_apply]
    generalize g j = a
    obtain ⟨i,k⟩ := a
    rw [hf,map_sub,hr,sub_neg_eq_add,toMul_add,Units.val_mul,sign (outside_sign hη hk hx)]

end Langlands.Endoscopy.GenericIntertwining
