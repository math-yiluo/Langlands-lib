import Langlands.Stabilization.Descent.AutomorphismTranslation

/-! # Galois invariance of the central translation -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter
open scoped Pointwise

namespace AutomorphismTranslation

variable {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

private theorem cocycleRelation {y : ComplexGL L.n × W} (hy : y ∈ D.group) :
    D.s * y.1 = D.cocycle y.2 * y.1 * D.s := by
  have h : D.s * y.1 * D.s⁻¹ = D.cocycle y.2 * y.1 := congrArg Prod.fst (D.conj y hy)
  rw [← h, inv_mul_cancel_right]

private theorem conjugateRelation {x : ComplexGL L.n} (hx : x ∈ D.aut)
    {y : ComplexGL L.n × W} (hy : y ∈ D.group) :
    x * D.s * x⁻¹ * y.1 = D.cocycle y.2 * y.1 * (x * D.s * x⁻¹) := by
  have hm := Subgroup.smul_mem_pointwise_smul y
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x⁻¹)) D.group hy
  rw [(D.aut.inv_mem hx).2.1, ConjAct.toConjAct_smul] at hm
  have he := cocycleRelation D hm
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, MonoidHom.inl_apply,
    one_mul, inv_one, mul_one, inv_inv] at he
  have hc : x * D.cocycle y.2 = D.cocycle y.2 * x :=
    Subgroup.mem_centralizer_iff.mp (D.isCocycle.2.1 y.2).2 x hx.1
  calc
    _ = x * (D.s * (x⁻¹ * y.1 * x)) * x⁻¹ := by group
    _ = x * (D.cocycle y.2 * (x⁻¹ * y.1 * x) * D.s) * x⁻¹ := by rw [he]
    _ = (x * D.cocycle y.2) * (x⁻¹ * y.1 * x) * D.s * x⁻¹ := by group
    _ = _ := by rw [hc]; group

private theorem fixedOfCommutes {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup)
    (hc : ∀ y ∈ D.group, y.1 * z = z * y.1) : z ∈ fixedG L := by
  refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  obtain ⟨c, _, hs⟩ := D.split
  obtain ⟨hyc, he⟩ := hs y.2
  have hg : y.1 * (c y.2).1⁻¹ ∈ L.dual := by
    have ht := L.group.mul_mem hy (L.group.inv_mem (D.le hyc))
    change (y.1 * (c y.2).1⁻¹, y.2 * (c y.2).2⁻¹) ∈ L.group at ht
    rw [he, mul_inv_cancel] at ht
    exact ht
  have h₁ := Subgroup.mem_centralizer_iff.mp hz.2 _ hg
  have h₂ := hc _ hyc
  refine Prod.ext ?_ (by simp)
  change y.1 * z = z * y.1
  calc
    _ = y.1 * (c y.2).1⁻¹ * ((c y.2).1 * z) := by group
    _ = y.1 * (c y.2).1⁻¹ * z * (c y.2).1 := by rw [h₂, mul_assoc (y.1 * _)]
    _ = _ := by rw [h₁]; group

private theorem fixedTranslation {x z : ComplexGL L.n} (hx : x ∈ D.aut)
    (hz : z ∈ center L.toMatrixLGroup) (he : x * D.s * x⁻¹ = z * D.s) : z ∈ fixedG L := by
  refine fixedOfCommutes D hz fun y hy => ?_
  have h := conjugateRelation D hx hy
  have hc : D.cocycle y.2 * z = z * D.cocycle y.2 :=
    Subgroup.mem_centralizer_iff.mp hz.2 _ (D.isCocycle.2.1 y.2).1
  rw [he, mul_assoc z, cocycleRelation D hy, ← mul_assoc z, ← mul_assoc z,
    ← hc] at h
  apply mul_left_cancel (a := D.cocycle y.2)
  apply mul_right_cancel (b := D.s)
  simpa only [mul_assoc] using h.symm

omit [TopologicalSpace W] in
private theorem mem_fixed_iff (z : ComplexGL L.n) : z ∈ fixedG L ↔
    z ∈ L.dual ∧ ∀ y ∈ L.group, y.1 * z = z * y.1 := by
  constructor
  · intro h
    exact ⟨h.1, fun y hy => congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp h.2 y hy)⟩
  · rintro ⟨hz, hc⟩
    exact ⟨hz, Subgroup.mem_centralizer_iff.mpr fun y hy => Prod.ext (hc y hy) (by simp)⟩

omit [TopologicalSpace W] in
private theorem twistFixed {z : ComplexGL L.n} (hz : z ∈ fixedG L) :
    L.twist⁻¹ * z * L.twist ∈ fixedG L := by
  obtain ⟨hz, hc⟩ := (mem_fixed_iff z).mp hz
  refine (mem_fixed_iff _).mpr ⟨?_, fun y hy => ?_⟩
  · have h := L.twist_conj_inv (z, 1) hz
    change (L.twist⁻¹ * z * L.twist, 1) ∈ L.group
    simpa only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul] using h
  · have h : L.twist * y.1 * L.twist⁻¹ * z = z * (L.twist * y.1 * L.twist⁻¹) :=
      hc _ (L.twist_conj y hy)
    calc
      _ = L.twist⁻¹ * (L.twist * y.1 * L.twist⁻¹ * z) * L.twist := by group
      _ = _ := by rw [h]; group

end AutomorphismTranslation

open AutomorphismTranslation

/-- Both central factors of an automorphism of a twisted endoscopic datum
take values in the fixed centre. -/
theorem automorphismTranslation : AutomorphismTranslationStatement := by
  intro W _ _ L a D
  have h (x : D.aut) : ∃ z : fixedG L, x.val * D.s * x.val⁻¹ = z.val * D.s := by
    obtain ⟨z, hz, he⟩ := x.property.2.2
    exact ⟨⟨z, fixedTranslation D x.property hz he⟩, he⟩
  choose z hz using h
  let l : D.aut →* fixedG L := {
    toFun := z
    map_one' := by
      apply Subtype.ext
      apply mul_right_cancel (b := D.s)
      rw [← hz]
      simp
    map_mul' := by
      intro x y
      have he : (z x).val * (z y).val = (z y).val * (z x).val :=
        ((mem_fixed_iff _).mp (z y).property).2 ((z x).val, 1) (z x).property.1
      have hc' : x.val * (z y).val = (z y).val * x.val :=
        ((mem_fixed_iff _).mp (z y).property).2 (x.val, 1) x.property.1
      apply Subtype.ext
      apply mul_right_cancel (b := D.s)
      rw [← hz, Subgroup.coe_mul, Subgroup.coe_mul, he]
      calc
        _ = x.val * (y.val * D.s * y.val⁻¹) * x.val⁻¹ := by group
        _ = (x.val * (z y).val) * D.s * x.val⁻¹ := by rw [hz, ← mul_assoc]
        _ = (z y).val * (x.val * D.s * x.val⁻¹) := by rw [hc']; group
        _ = _ := by rw [hz, mul_assoc]
  }
  let r : D.aut →* fixedG L := {
    toFun x := ⟨_, twistFixed (l x).property⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by
      intro x y
      apply Subtype.ext
      simp only [map_mul, Subgroup.coe_mul]
      group
  }
  refine ⟨l, r, fun x => ⟨hz x, ?_⟩⟩
  have hc : D.s * L.twist⁻¹ * (z x).val = (z x).val * (D.s * L.twist⁻¹) :=
    ((mem_fixed_iff _).mp (z x).property).2 (D.s * L.twist⁻¹, 1) D.s_mem
  change _ = D.s * (L.twist⁻¹ * (z x).val * L.twist)
  rw [hz, ← mul_assoc, ← mul_assoc, hc]
  group

end Langlands.Stabilization.Descent
