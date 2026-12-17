import Langlands.Endoscopy.Weighted.IntegralTwistClasses
import Mathlib.Tactic.Group

/-! # Integral twist classes and the image of the transported fixed subgroup -/

namespace Langlands.Endoscopy.Weighted

open Langlands.GroupTheory

universe u v w
variable {K : Type u} [Group K] {C : Type v} [CommGroup C]
  {φ : K ≃* K} {I : Subgroup K} {q : I →* C} {σ : C ≃* C}

namespace IntegralTwist

/-- The Frobenius defect viewed in the stable subgroup. -/
private def defect (y : IntegralTwist φ I) : I := ⟨(φ y.val)⁻¹ * y.val, y.property⟩

private lemma fixed_iff (φ : K ≃* K) (x z : K) :
    φ (x * z⁻¹) = x * z⁻¹ ↔ (φ x)⁻¹ * x = (φ z)⁻¹ * z := by
  rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, mul_assoc]
  exact eq_comm

/-- A right translation contributes exactly the change of twist of its component. -/
private lemma translate (h : IntegralComponentData φ I q σ) (y : IntegralTwist φ I) (a : I) :
    ∃ x : IntegralTwist φ I, x.val = y.val * a.val ∧
      q (defect x) = q (defect y) * twistChange σ (q a) := by
  let d : I := (⟨φ a.val, h.stable a⟩ : I)⁻¹ * defect y * a
  have hd : (φ (y.val * a.val))⁻¹ * (y.val * a.val) = d.val := by
    change _ = (φ a.val)⁻¹ * ((φ y.val)⁻¹ * y.val) * a.val
    rw [map_mul, mul_inv_rev]
    group
  refine ⟨⟨y.val * a.val, hd ▸ d.property⟩, rfl, ?_⟩
  rw [show defect ⟨y.val * a.val, _⟩ = d from Subtype.ext hd]
  unfold d
  rw [map_mul, map_mul, map_inv, h.equivariant]
  change _ = q (defect y) * (q a * (σ (q a))⁻¹)
  ac_rfl

/-- Reduce to a prescribed central defect by translating in the kernel.
The witness `w⁻¹ * y.val` permits the restricted use of Lang solvability. -/
private lemma normalize (h : IntegralComponentData φ I q σ) (y : IntegralTwist φ I)
    (s : I) (hs : s.val ∈ Subgroup.center K) (w : K) (hw : (φ w)⁻¹ * w = s.val)
    (hq : q s = q (defect y)) :
    ∃ b : I, q b = 1 ∧ (φ (y.val * b.val⁻¹))⁻¹ * (y.val * b.val⁻¹) = s.val := by
  have hk : q (s⁻¹ * defect y) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
  have hw' : w * (φ w)⁻¹ = s.val := by
    rw [mul_inv_eq_iff_eq_mul, ← Subgroup.mem_center_iff.mp hs]
    exact inv_mul_eq_iff_eq_mul.mp hw
  have hd : (φ (w⁻¹ * y.val))⁻¹ * (w⁻¹ * y.val) = (s⁻¹ * defect y).val := by
    change _ = s.val⁻¹ * ((φ y.val)⁻¹ * y.val)
    rw [← mul_assoc s.val⁻¹,
      ← Subgroup.mem_center_iff.mp ((Subgroup.center K).inv_mem hs) (φ y.val)⁻¹,
      ← hw', map_mul, map_inv]
    group
  obtain ⟨b, hb, he⟩ := h.lang _ hk ⟨_, hd⟩
  change (φ b.val)⁻¹ * b.val = s.val⁻¹ * ((φ y.val)⁻¹ * y.val) at he
  refine ⟨b, hb, ?_⟩
  calc
    _ = φ b.val * ((φ y.val)⁻¹ * y.val) * b.val⁻¹ := by rw [map_mul, map_inv]; group
    _ = s.val := by
      rw [inv_mul_eq_iff_eq_mul.mp he.symm, ← mul_assoc, Subgroup.mem_center_iff.mp hs]
      group

/-- Test whether a right multiplier in a prescribed component takes `y` to the
fixed left orbit of `z`. Specializing to `z = y` computes the stabilizer image. -/
private lemma component_iff (h : IntegralComponentData φ I q σ) (y z : IntegralTwist φ I)
    (c : C) : twistChange σ c = (q (defect y))⁻¹ * q (defect z) ↔
      ∃ a : I, q a = c ∧ φ (y.val * a.val * z.val⁻¹) = y.val * a.val * z.val⁻¹ := by
  rw [eq_comm, inv_mul_eq_iff_eq_mul]
  constructor
  · intro hc
    obtain ⟨a, ha, _⟩ := h.lift c
    obtain ⟨x, hx, hqx⟩ := translate h y a
    rw [ha, ← hc] at hqx
    obtain ⟨s, hqs, hs, w, hw⟩ := h.lift (q (defect z))
    obtain ⟨b, hb, hxb⟩ := normalize h x s hs w hw (hqs.trans hqx.symm)
    obtain ⟨d, hd, hzd⟩ := normalize h z s hs w hw hqs
    refine ⟨a * b⁻¹ * d, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hb, hd, ha, inv_one, mul_one, mul_one]
    have hf := (fixed_iff φ _ _).mpr (hxb.trans hzd.symm)
    rw [show y.val * (a * b⁻¹ * d : I).val * z.val⁻¹ =
        x.val * b.val⁻¹ * (z.val * d.val⁻¹)⁻¹ by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hx]
      group]
    exact hf
  · rintro ⟨a, rfl, hf⟩
    obtain ⟨x, hx, hqx⟩ := translate h y a
    rw [← hx, fixed_iff] at hf
    rw [← hqx, show defect x = defect z from Subtype.ext hf]

private lemma class_iff (h : IntegralComponentData φ I q σ) (y z : IntegralTwist φ I) :
    integralTwistClass φ q σ y = integralTwistClass φ q σ z ↔ SameIntegralTwist φ I y z := by
  change (↑(q (defect y)) : TwistCoinvariants σ) = ↑(q (defect z)) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, _, hf⟩ := (component_iff h y z c).mp hc
    refine ⟨(y.val * a.val * z.val⁻¹)⁻¹, a, by rw [map_inv, hf], ?_⟩
    group
  · rintro ⟨g, a, hg, hz⟩
    refine ⟨q a, (component_iff h y z (q a)).mpr ⟨a, rfl, ?_⟩⟩
    rw [show y.val * a.val * z.val⁻¹ = g⁻¹ by rw [hz]; group, map_inv, hg]

private lemma fixed_image (h : IntegralComponentData φ I q σ) (y : IntegralTwist φ I) :
    (twistFixedSubgroup φ I y.val).map q = (twistChange σ).ker := by
  ext c
  rw [Subgroup.mem_map, MonoidHom.mem_ker, ← inv_mul_cancel (q (defect y)), component_iff h y y]
  exact ⟨fun ⟨a, ha, hc⟩ => ⟨a, hc, ha⟩, fun ⟨a, hc, ha⟩ => ⟨a, ha, hc⟩⟩

end IntegralTwist

/-- Defect classes parametrize integral double classes. Their number equals
the component index in each transported fixed subgroup. -/
theorem integralTwistClasses : IntegralTwistClassesStatement.{u, v, w} := by
  intro K _ C _ _ φ I q σ h
  refine ⟨IntegralTwist.class_iff h, ?_⟩
  intro Y t hex hsep
  let f := fun i => integralTwistClass φ q σ (t i)
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => hsep i j ((IntegralTwist.class_iff h _ _).mp hij), ?_⟩
    intro ξ
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective (twistChange σ).range ξ
    obtain ⟨s, hs, _, y, hy⟩ := h.lift c
    let z : IntegralTwist φ I := ⟨y, hy ▸ s.property⟩
    obtain ⟨i, hi⟩ := hex z
    refine ⟨i, ((IntegralTwist.class_iff h _ _).mpr hi).trans ?_⟩
    change twistClass σ (q (IntegralTwist.defect z)) = ξ
    rw [show IntegralTwist.defect z = s from Subtype.ext hy, hs]
    exact hc
  refine ⟨hf, Finite.of_injective f hf.injective, ?_⟩
  intro y
  rw [Nat.card_eq_of_bijective f hf, Subgroup.relIndex_ker, IntegralTwist.fixed_image h y]
  exact Subgroup.index_range (f := twistChange σ)

end Langlands.Endoscopy.Weighted
