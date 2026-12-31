import Langlands.Endoscopy.Rigid.Global.TateLatticeRestriction
import Langlands.Endoscopy.Rigid.Global.TateLatticeCoordinates
import Langlands.ClassFieldTheory.Global.ArchimedeanLocalHerbrand
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean

/-! # The local sign class and lattice expressions at infinity -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open _root_.CategoryTheory Tate groupCohomology ComplexConjugate
open scoped Classical NumberField

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem order_two {B : Type u} [AddCommGroup B] (h : Nat.card B = 2) (a : B)
    (ha : a ≠ 0) : addOrderOf a = 2 ∧ ∀ b, ∃ m : ℤ, b = m • a := by
  have hu := (Nat.card_eq_two_iff' (0 : B)).mp h
  constructor
  · apply addOrderOf_eq_prime _ ha
    rw [two_smul]
    by_contra hn
    exact ha (add_right_cancel ((hu.unique hn ha).trans (zero_add a).symm))
  intro b
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, zero_smul]⟩
  exact ⟨1, by rw [one_smul]; exact hu.unique hb ha⟩

section Sign

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
    (w : InfinitePlace E)

local notation "H" => MulAction.stabilizer Gal(E/F) w
local notation "M" => infiniteLocalRepresentation F w

private theorem sign_tate [Fintype (MulAction.stabilizer Gal(E/F) w)] (c : cocycles₂ M)
    (h1 : c (1,1) = 0) (hs : ∀ s : H, s ≠ 1 → infiniteLocalValue w (c (s,s)) = -1) :
    IsTateClass M (H2π M c) := by
  have honly (s t : H) (h : s ≠ 1) (k : t ≠ 1) : s = t := by
    have u := (eq_one_or_isConj_of_mem_stabilizer s.2).resolve_left (fun he => h (Subtype.ext he))
    have v := (eq_one_or_isConj_of_mem_stabilizer t.2).resolve_left (fun he => k (Subtype.ext he))
    exact Subtype.ext (u.ext v)
  have hcard : Nat.card H ≤ 2 := by
    by_cases h : ∃ s : H, s ≠ 1
    · obtain ⟨s,hs'⟩ := h
      exact le_of_eq ((Nat.card_eq_two_iff' (1 : H)).mpr ⟨s,hs',fun t ht => honly t s ht hs'⟩)
    push Not at h
    have : Subsingleton H := ⟨fun a b => (h a).trans (h b).symm⟩
    rw [Nat.card_of_subsingleton (1 : H)]
    decide
  obtain ⟨hH,hN⟩ := infiniteLocal_cohomology F w
  refine isTateClass_of_card_le_two _ _ hcard (ModuleCat.isZero_iff_subsingleton.mpr hH) ?_
  intro h
  apply order_two (hN.trans h)
  obtain ⟨s,hn,_⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h
  have hsq : s*s = 1 :=
    (congrArg (· * s) (honly s s⁻¹ hn (inv_ne_one.mpr hn))).trans (inv_mul_cancel s)
  have hc := (eq_one_or_isConj_of_mem_stabilizer s.2).resolve_left (fun he => hn (Subtype.ext he))
  intro hz
  obtain ⟨b,hb⟩ := (H2π_eq_zero_iff c).mp hz
  have hb₀ : b 1 = 0 := by
    have u := congrFun hb (1,1)
    change (M).ρ 1 (b 1) - b (1*1) + b 1 = c (1,1) at u
    simpa only [map_one,Module.End.one_apply,one_mul,sub_self,zero_add,h1] using u
  have u := congrFun hb (s,s)
  change (M).ρ s (b s) - b (s*s) + b s = c (s,s) at u
  rw [hsq,hb₀,sub_zero] at u
  have hv := congrArg (infiniteLocalValue w) u
  have hc' : infiniteLocalValue w ((M).ρ s (b s)) = conj (infiniteLocalValue w (b s)) :=
    infiniteLocalValue_ρ_of_isConj hc _
  rw [infiniteLocalValue_add, hc', Complex.conj_mul', hs s hn] at hv
  have hr : ‖infiniteLocalValue w (b s)‖ ^ 2 = -1 := Complex.ofReal_injective (by
    push_cast; exact hv)
  nlinarith [sq_nonneg ‖infiniteLocalValue w (b s)‖]

end Sign

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (v : InfinitePlace F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "A" => Additive J
local notation "w" => realPlace ι E v
local notation "H" => MulAction.stabilizer Gal(E/F) w
local notation "M" => infiniteLocalRepresentation F w
local notation "D" => Level.Quot (i.atPlace ι (Sum.inl v))
local notation "δ" => i.incl ι (Sum.inl v)

attribute [local instance] Index.quotientIdeleAction Index.localIdeleAction additiveAction

private def archEquiv : D ≃* H :=
  MulEquiv.ofBijective ((i.toGal ι (.inl v)).codRestrict (H)
    (fun d => (arch_range ι i v _).mp ⟨d,rfl⟩)) (by
      constructor
      · intro a b he
        exact i.toGal_injective ι (.inl v) (congrArg Subtype.val he)
      · intro a
        obtain ⟨d,hd⟩ := (arch_range ι i v _).mpr a.2
        exact ⟨d,Subtype.ext hd⟩)

private abbrev archRead : A →+ M := (infiniteLocalProjection F w).hom.toLinearMap.toAddMonoidHom
private abbrev archInsert : M →+ A := (infiniteLocalEmbedding F w).hom.toLinearMap.toAddMonoidHom

local notation "e" => archEquiv ι i v
local notation "p" => archRead ι i v
local notation "j" => archInsert ι i v
local notation "k" => i.tateInfinite ι v

private theorem arch_read (d : D) (a : A) : p (δ d • a) = (M).ρ (e d) (p a) :=
  Rep.hom_comm_apply (infiniteLocalProjection F w) (e d) a

private def archC : cocycles₂ M := by
  let l (a b : D) := Additive.ofMul (k (a,b))
  refine ⟨fun t => p (l ((e).symm t.1) ((e).symm t.2)), (mem_cocycles₂_iff _).mpr ?_⟩
  intro a b f
  have h (d g t : D) : δ d • l g t + l d (g*t) = l (d*g) t + l d g :=
    congrArg Additive.ofMul ((k).cocycle d g t).symm
  have r := congrArg (p) (h ((e).symm a) ((e).symm b) ((e).symm f))
  rw [map_add, map_add, arch_read, MulEquiv.apply_symm_apply] at r
  simp only [map_mul]
  exact r.symm

private theorem archC_tate : IsTateClass M (H2π M (archC ι i v)) := by
  apply sign_tate w
  · change p (Additive.ofMul (k ((e).symm 1,(e).symm 1))) = 0
    rw [map_one, NormalizedTwoCocycle.normalized]
    exact map_zero p
  intro s hs
  have hd : (e).symm s ≠ 1 := by simpa using hs
  change infiniteLocalValue w (p (Additive.ofMul (k ((e).symm s,(e).symm s)))) = -1
  rw [Index.tateInfinite_nontrivial ι i v hd]
  change infiniteLocalValue w (Additive.ofMul (ideleInfiniteCoordinate w
    (IdeleGroup.ofCompletion _ E w (-1)))) = -1
  rw [ideleInfiniteCoordinate_ofCompletion_self]
  change InfinitePlace.Completion.extensionEmbedding w (-1) = -1
  rw [map_neg,map_one]

variable {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

theorem infinite_expression (z : i.level.Quot → i.level.Quot → X →+ A) (hz : Cocycle z) :
    Expression δ (proj ι i (.inl v)) z (fun d f => Additive.ofMul (i.tateLocal ι (.inl v) (d,f))) := by
  refine resolve _ _ _ hz _ e M (archC ι i v) (archC_tate ι i v) p j (arch_read ι i v)
    (fun d a => Rep.hom_comm_apply (infiniteLocalEmbedding F w) (e d) a)
    (fun _ _ _ => rfl) ⟨fun _ => 0, ?_⟩
  intro d f
  rw [smul_zero, sub_zero, add_zero, add_zero]
  change j (p (Additive.ofMul (k ((e).symm (e d),(e).symm (e f))))) = Additive.ofMul (k (d,f))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  by_cases h : d = 1 ∨ f = 1
  · have h0 : Additive.ofMul (k (d,f)) = 0 := by
      rw [show k (d,f) = 1 by simp [Index.tateInfinite,h]]
      rfl
    rw [h0, map_zero, map_zero]
  have hd := not_or.mp h
  rw [i.infinite_eq ι v hd.2 hd.1, i.tateInfinite_nontrivial ι v hd.1]
  change Additive.ofMul (IdeleGroup.ofCompletion _ E w (ideleInfiniteCoordinate w
    (IdeleGroup.ofCompletion _ E w (-1)))) = _
  rw [ideleInfiniteCoordinate_ofCompletion_self]
  rfl

end Langlands.Endoscopy.Rigid.Global.TateLattice
