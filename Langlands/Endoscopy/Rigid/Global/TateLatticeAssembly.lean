import Langlands.Endoscopy.Rigid.Global.TateLatticeFinite
import Langlands.Endoscopy.Rigid.Global.TateLatticeInfinite

/-! # Assembly of the degree-two expression in idèles -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open NumberField Galois IsDedekindDomain ClassFieldTheory.Global
open scoped Classical NumberField

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)
    {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "A" => Additive J
local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι

attribute [local instance] Index.quotientIdeleAction Index.localIdeleAction additiveAction

section Orbit

variable (v : Place F)

local notation "D" => Level.Quot (i.atPlace ι v)
local notation "V" => i.Above ι v
local notation "s" => i.tateSection ι v
local notation "P" => proj ι i v

private theorem orbit (z : Q → Q → X →+ A) (hz : Cocycle z) (k : D → D → A)
    (he : Expression (i.incl ι v) P z k) (c : Q → Q → V → A) (t : Q → V → A)
    (ht : ∀ (q r : Q) (w : V), c q r w =
      (s).rep w • k ((s).step q w) ((s).step r (q⁻¹ • w)) +
      (q • t r (q⁻¹ • w) - t (q*r) w + t q w)) :
    ∃ (d : V → X →+ ℤ) (b : Q → X →+ A),
      (∀ (q : Q) w x, d (q • w) (q • x) = d w x) ∧
      ∀ q r x, component ι i v (z q r x) = (∑ w, d w x • c q r w) +
        (q • b r (q⁻¹ • x) - b (q*r) x + b q x) := by
  obtain ⟨l,a,hl,ha⟩ := he
  let d (w : V) := pre l ((s).rep w)⁻¹
  let b (q : Q) (w : V) := primitive s P z a q w - times (d w) (t q w)
  have hd (q : Q) (w : V) (x : X) : d (q⁻¹ • w) (q⁻¹ • x) = d w x :=
    induced_weight s l hl q w x
  have h (q r : Q) (w : V) (x : X) : translated s P w (z q r x) = d w x • c q r w +
      (q • b r (q⁻¹ • w) (q⁻¹ • x) - b (q*r) w x + b q w x) := by
    rw [induce s P (proj_smul ι i v) z hz k l a ha, ht]
    simp only [b, AddMonoidHom.sub_apply, times_apply, hd, smul_sub, zsmul_add, zsmul_sub,
      smul_comm q (d w x)]
    unfold d
    abel
  refine ⟨d,fun q => ∑ w, b q w, ?_, ?_⟩
  · intro q w x
    simpa only [inv_inv] using hd q⁻¹ w x
  intro q r x
  simp only [component, h, AddMonoidHom.finsetSum_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.smul_sum]
  have hr := Equiv.sum_comp (MulAction.toPerm q⁻¹) (fun w : V => q • b r w (q⁻¹ • x))
  change ∑ w : V, q • b r (q⁻¹ • w) (q⁻¹ • x) = ∑ w : V, q • b r w (q⁻¹ • x) at hr
  rw [hr]

end Orbit

variable [Module.Free ℤ X] [Module.Finite ℤ X] (z : i.level.Quot → i.level.Quot → X →+
  Additive (IdeleGroup (𝓞 i.field) i.field)) (hz : Cocycle z)

include hz in
private theorem at_good (v : HeightOneSpectrum (𝓞 F)) (hg : Good ι i z v) :
    ∃ b : Q → X →+ A, ∀ q r x,
      component ι i (.inr v) (z q r x) = q • b r (q⁻¹ • x) - b (q*r) x + b q x := by
  obtain ⟨_,b,_,hb⟩ := orbit ι i (.inr v) z hz _ (good_expression ι i z hz v hg)
    (fun _ _ _ => 0) (fun _ _ => 0) (by intros; simp)
  exact ⟨b,fun q r x => by simpa using hb q r x⟩

include hz in
private theorem at_place (v : Place F) : Expression (i.incl ι v) (proj ι i v) z
    (fun d f => Additive.ofMul (i.tateLocal ι v (d,f))) := by
  cases v with
  | inl v => exact infinite_expression ι i v z hz
  | inr v => exact finite_expression ι i z hz v

/-- Additive coordinates of a simultaneous Tate cocycle. -/
def entries (c : i.TateCocycle ι) (q r : Q) (w : W) : A := Additive.ofMul ((c (q,r)).val w)

private theorem combine {Y : Type u} [AddCommGroup Y] (a b c d e f g : Y) :
    a + b + (c + d + e - f) - g = e + ((b + d) - (g + f) + (a + c)) := by abel

private theorem compare (c : i.TateCocycle ι) (hc : c.IsFundamental) (v : ↥i.places) :
    ∃ t : Q → i.Above ι v.val → A, ∀ q r w, entries ι i c q r ⟨v,w⟩ =
      Additive.ofMul ((i.tateSection ι v.val).two (i.tateLocal ι v.val) q r w) +
        (q • t r (q⁻¹ • w) - t (q*r) w + t q w) := by
  let s := i.tateSection ι v.val
  obtain ⟨u,hu⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq (hc.2 v)
  let a (q : Q) (w : i.Above ι v.val) := Additive.ofMul (c.adjustEntry q ⟨v,w⟩)
  let b (q : Q) (w : i.Above ι v.val) := Additive.ofMul (s.induced u q w)
  refine ⟨fun q w => a q w + b q w, ?_⟩
  intro q r w
  let y := Additive.ofMul (s.two (c.localComponent v) q r w)
  have h₁ : entries ι i c q r ⟨v,w⟩ + a (q*r) w = a q w + q • a r (q⁻¹ • w) + y :=
    congrArg Additive.ofMul (c.adjustEntry_spec q r ⟨v,w⟩)
  have h₂ : y + b (q*r) w = b q w + q • b r (q⁻¹ • w) +
      Additive.ofMul (s.two (i.tateLocal ι v.val) q r w) :=
    congrArg Additive.ofMul (s.two_congr (c.localComponent v) (fun _ _ => rfl)
      (i.tateLocal ι v.val) u hu q r w)
  rw [eq_sub_iff_add_eq.mpr h₁, eq_sub_iff_add_eq.mpr h₂, smul_add]
  unfold s
  exact combine _ _ _ _ _ _ _

include hz in
/-- Assemble a divisor and an idèle cochain before correction of the degree. -/
theorem assemble (hi : i.Admissible ι) (hg : ∀ v, Sum.inr v ∉ i.places → Good ι i z v)
    (c : i.TateCocycle ι) (hc : c.IsFundamental) :
    ∃ (d : W → X →+ ℤ) (b : Q → X →+ A), (∀ (q : Q) w x, d (i.shift ι q w) (q • x) = d w x) ∧
      ∀ q r x, z q r x = (∑ w, d w x • entries ι i c q r w) +
        (q • b r (q⁻¹ • x) - b (q*r) x + b q x) := by
  obtain ⟨a,ha⟩ := glue ι i z hi hg (at_good ι i z hz)
  choose t ht using compare ι i c hc
  choose d b hd hb using fun v : ↥i.places => orbit ι i v.val z hz _ (at_place ι i z hz v.val)
    (fun q r w => entries ι i c q r ⟨v,w⟩) (t v) (ht v)
  refine ⟨fun w => d w.1 w.2, fun q => a q + ∑ v, b v q, fun q w x => hd w.1 q w.2 x, ?_⟩
  intro q r x
  have he := ha q r x
  simp only [rest, hb, Finset.sum_add_distrib, Finset.sum_sub_distrib] at he
  rw [Fintype.sum_sigma]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, smul_add, Finset.smul_sum]
  rw [sub_eq_iff_eq_add.mp he]
  abel

end Langlands.Endoscopy.Rigid.Global.TateLattice
