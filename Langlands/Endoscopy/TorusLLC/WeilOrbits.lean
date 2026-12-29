import Langlands.Endoscopy.TorusLLC.WeilModule
import Langlands.Cohomology.Tate.NormCoinvariants

/-! # Orbit sums and coinvariants of a Weil module -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.WeilPresentation

open scoped Classical
open Tate

universe u

variable {W G A : Type u} [Group W] [Group G] [CommGroup A] [Fintype G]
  (P : WeilPresentation W G A) (H : Subgroup G) [Fintype H]

/-- The subgroup lying over `H`. -/
abbrev above := H.comap P.π

/-- The norm in the restricted module in additive coordinates. -/
def orbitNorm : Space G A →+ Space G A :=
  (Rep.res H.subtype P.moduleRep).ρ.norm.toAddMonoidHom

theorem orbitNorm_apply (b : Space G A) : P.orbitNorm H b = ∑ h : H, P.action h.val b := by
  change (∑ h : H, P.action h.val) b = _
  rw [LinearMap.sum_apply]

theorem orbitNorm_coeff (b : Space G A) (i : G) :
    (P.orbitNorm H b).2.val i = ∑ h : H, b.2.val (h.val⁻¹ * i) := by
  change coeff A i (P.orbitNorm H b) = _
  rw [P.orbitNorm_apply, map_sum]
  exact Finset.sum_congr rfl (fun h _ => P.action_snd h.val b i)

theorem orbitNorm_fixed (b : Space G A) (h : H) :
    P.action h.val (P.orbitNorm H b) = P.orbitNorm H b :=
  (Rep.res H.subtype P.moduleRep).ρ.self_norm_apply h b

/-- Projection to the coinvariants for the subgroup. -/
def coin : Space G A →+ (Rep.res H.subtype P.moduleRep).ρ.Coinvariants :=
  (Representation.Coinvariants.mk (Rep.res H.subtype P.moduleRep).ρ).toAddMonoidHom

omit [Fintype H] in
theorem coin_action (h : H) (b : Space G A) : P.coin H (P.action h.val b) = P.coin H b :=
  Representation.Coinvariants.mk_self_apply (Rep.res H.subtype P.moduleRep).ρ h b

/-- In coinvariants the crossed homomorphism restricts to a homomorphism on the preimage. -/
def coinAbove : Additive (P.above H) →+ (Rep.res H.subtype P.moduleRep).ρ.Coinvariants where
  toFun w := P.coin H (P.u w.toMul.val)
  map_zero' := by change P.coin H (P.u 1) = _; simp
  map_add' v w := by
    change P.coin H (P.u (v.toMul.val * w.toMul.val)) = _
    rw [P.crossed, map_add, P.coin_action H ⟨_, v.toMul.property⟩]

private theorem sum_orbits {C : Type*} [AddCommMonoid C] (f : G → C) :
    (∑ g, f g) = ∑ r : G ⧸ H, ∑ h : H, f (h.val⁻¹ * r.out⁻¹) := by
  let e : (G ⧸ H) × H → G := fun p => p.2.val⁻¹ * p.1.out⁻¹
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨r, h⟩ ⟨t, k⟩ heq
      have hre (r : G ⧸ H) (h : H) : (QuotientGroup.mk (e (r, h))⁻¹ : G ⧸ H) = r := by
        simp [e, QuotientGroup.mk_mul_of_mem _ h.property]
      have : r = t := by rw [← hre r h, heq, hre]
      subst t
      change h.val⁻¹ * r.out⁻¹ = k.val⁻¹ * r.out⁻¹ at heq
      exact Prod.ext rfl (Subtype.ext (inv_injective (mul_right_cancel heq)))
    · intro g
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
      exact ⟨(QuotientGroup.mk g⁻¹, h⁻¹), by simp [e, hh]⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective e he _ f (fun _ => rfl)).symm

/-- A vanishing norm in the augmentation coordinate means that the coinvariant
class is represented by a single Weil element over the subgroup. -/
theorem coin_exists (b : Space G A) (hb : (P.orbitNorm H b).2 = 0) :
    ∃ w : P.above H, P.coin H b = P.coin H (P.u w.val) := by
  let m := (QuotientAddGroup.mk' (P.coinAbove H).range).comp (P.coin H)
  have hm (w : W) (hw : P.π w ∈ H) : m (P.u w) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨Additive.ofMul (⟨w, hw⟩ : P.above H), rfl⟩
  have ha (h : H) (x : Space G A) : m (P.action h.val x) = m x := by
    simp only [m, AddMonoidHom.comp_apply, P.coin_action]
  have he (h : H) (g : G) : m (P.u (P.s (h.val⁻¹ * g))) = m (P.u (P.s g)) := by
    let w := P.s (h.val⁻¹ * g) * (P.s g)⁻¹
    have hw : P.π w = h.val⁻¹ := by simp [w, P.proj]
    have ht : P.s (h.val⁻¹ * g) = w * P.s g := by simp [w]
    rw [ht, P.crossed, map_add, hm w (by rw [hw]; exact H.inv_mem h.property), zero_add, hw]
    exact ha h⁻¹ _
  have hzero : m b = 0 := by
    obtain ⟨k, hk⟩ := P.u_decompose b
    rw [hk, map_add, hm k.val (by rw [MonoidHom.mem_ker.mp k.property]; exact H.one_mem),
      zero_add, map_sum, sum_orbits H]
    apply Finset.sum_eq_zero
    intro r _
    have hz := P.orbitNorm_coeff H b r.out⁻¹
    rw [hb] at hz
    simp only [map_zsmul, he, ← Finset.sum_smul, ← hz]
    exact zero_smul ℤ _
  have hmem : P.coin H b ∈ (P.coinAbove H).range := (QuotientAddGroup.eq_zero_iff _).mp hzero
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w.toMul, hw.symm⟩

/-- The norm surjects onto the augmentation component of every fixed vector. -/
theorem orbitNorm_snd_surjective (b : Space G A) (hb : ∀ h : H, P.action h.val b = b) :
    ∃ x : Space G A, (P.orbitNorm H x).2 = b.2 := by
  let d : G → ℤ := fun i => if i = (QuotientGroup.mk i⁻¹ : G ⧸ H).out⁻¹ then b.2.val i else 0
  have hd (i : G) : ∑ h : H, d (h.val⁻¹ * i) = b.2.val i := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H i⁻¹
    have hterm (h : H) : d (h.val⁻¹ * i) = if h = k then b.2.val i else 0 := by
      have hi := P.action_snd h.val b i
      rw [hb] at hi
      have he : (h.val⁻¹ * i = (i⁻¹ * k.val)⁻¹) ↔ h = k := by
        rw [mul_inv_rev, inv_inv, mul_left_inj, inv_inj]
        exact Subtype.val_injective.eq_iff
      unfold d
      rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ h.property, hk, if_congr he hi.symm rfl]
    simp [hterm]
  have hz : ∑ g, d g = 0 := by
    have hsum : ∑ i, ∑ h : H, d (h.val⁻¹ * i) = 0 := by
      simp_rw [hd]
      exact b.2.property
    rw [Finset.sum_comm] at hsum
    have he (h : H) : (∑ i, d (h.val⁻¹ * i)) = ∑ i, d i :=
      Fintype.sum_equiv (Equiv.mulLeft h.val⁻¹) _ _ (fun _ => rfl)
    simp_rw [he] at hsum
    simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero] using hsum
  refine ⟨(0, ⟨d, hz⟩), Subtype.ext ?_⟩
  funext i
  exact (P.orbitNorm_coeff H _ i).trans (hd i)

theorem coin_norm (x : Space G A) :
    (coinvariantNorm (Rep.res H.subtype P.moduleRep) (P.coin H x)).val = P.orbitNorm H x :=
  rfl

/-- It suffices to check the norm on the image of the subgroup over `H`. -/
theorem norm_bijective
    (hs : ∀ a : Additive A, (∀ h : H, P.action h.val (a, 0) = (a, 0)) →
      ∃ w : P.above H, P.orbitNorm H (P.u w.val) = (a, 0))
    (hi : ∀ w : P.above H, P.orbitNorm H (P.u w.val) = 0 → P.coin H (P.u w.val) = 0) :
    Function.Bijective (coinvariantNorm (Rep.res H.subtype P.moduleRep)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective
      (Rep.res H.subtype P.moduleRep).ρ x
    have hz : P.orbitNorm H b = 0 := congrArg Subtype.val hx
    obtain ⟨w, hw⟩ := P.coin_exists H b (congrArg Prod.snd hz)
    change P.coin H b = 0
    rw [hw]
    apply hi
    rw [← P.coin_norm, ← hw]
    exact hz
  · intro b
    let y : Space G A := b.val
    have hy : ∀ h : H, P.action h.val y = y := b.property
    obtain ⟨x, hx⟩ := P.orbitNorm_snd_surjective H y hy
    let a := (y - P.orbitNorm H x).1
    have ha : (a, (0 : aug G)) = y - P.orbitNorm H x := by
      exact Prod.ext rfl (by simp [hx])
    obtain ⟨w, hw⟩ := hs a (by
      intro h
      rw [ha, map_sub, hy, P.orbitNorm_fixed])
    refine ⟨P.coin H (P.u w.val + x), Subtype.ext ?_⟩
    rw [P.coin_norm, map_add, hw, ha, sub_add_cancel]

end Langlands.Endoscopy.TorusLLC.WeilPresentation
