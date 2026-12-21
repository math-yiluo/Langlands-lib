import Langlands.Endoscopy.Data.KottwitzCenter
import Langlands.Endoscopy.Data.StandardOutKernelProof

/-! # Comparing the two automorphism conditions for elliptic endoscopic data -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open scoped Pointwise

universe u

namespace EndoscopicDatum

variable {W : Type u} [Group W] [TopologicalSpace W]

variable {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

private theorem mem_dual_of_mem_group {x : ComplexGL L.n × W} (hx : x ∈ D.group)
    (hw : x.2 = 1) : x.1 ∈ D.dual := by
  change (x.1, (1 : W)) ∈ D.group
  rw [← hw]
  exact hx

omit [TopologicalSpace W] in
private theorem mem_ambient_of_mem_group {x : ComplexGL L.n × W} (hx : x ∈ L.group)
    (hw : x.2 = 1) : x.1 ∈ L.dual := by
  change (x.1, (1 : W)) ∈ L.group
  rw [← hw]
  exact hx

omit [TopologicalSpace W] in
/-- Conjugation by a lift preserves the ambient center. -/
private theorem conj_fst_mem_center {x : ComplexGL L.n × W} (hx : x ∈ L.group)
    {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup) :
    x.1 * z * x.1⁻¹ ∈ center L.toMatrixLGroup := by
  have hm (u : ComplexGL L.n × W) (hu : u ∈ L.group) (y : ComplexGL L.n) (hy : y ∈ L.dual) :
      u.1 * y * u.1⁻¹ ∈ L.dual := by
    have h := L.group.mul_mem (L.group.mul_mem hu (show (y, (1 : W)) ∈ L.group from hy))
      (L.group.inv_mem hu)
    exact mem_ambient_of_mem_group (L := L) h (by simp)
  refine ⟨hm x hx z hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  have hy' : x.1⁻¹ * y * x.1 ∈ L.dual := by simpa using hm x⁻¹ (L.group.inv_mem hx) y hy
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
  calc
    _ = x.1 * (x.1⁻¹ * y * x.1 * z) * x.1⁻¹ := by group
    _ = x.1 * (z * (x.1⁻¹ * y * x.1)) * x.1⁻¹ := by rw [hc]
    _ = _ := by group

private theorem s_mem_centerFixed (hs : D.s ∈ D.dual) : D.s ∈ D.centerFixed := by
  refine ⟨⟨hs, Subgroup.mem_centralizer_iff.mpr fun y hy => (D.commute_s_of_mem_dual hy).symm⟩,
    fun x hx => ?_⟩
  have hc := congrArg Prod.fst (D.conj x hx)
  change D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 at hc
  have he : x.1 * D.s * x.1⁻¹ * D.s⁻¹ = (D.cocycle x.2)⁻¹ := by
    calc
      _ = (D.s * x.1 * D.s⁻¹ * x.1⁻¹)⁻¹ := by group
      _ = _ := by rw [hc, mul_inv_cancel_right]
  rw [he]
  exact (center L.toMatrixLGroup).inv_mem (D.isCocycle.2.1 _)

private theorem center_le_centerFixed
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual) :
    center L.toMatrixLGroup ≤ D.centerFixed := by
  intro g hg
  have hc : ∀ z ∈ D.dual, z * g = g * z :=
    fun z hz => Subgroup.mem_centralizer_iff.mp hg.2 z (D.dual_le hz)
  refine ⟨⟨hC g hg.1 hc, Subgroup.mem_centralizer_iff.mpr hc⟩, fun x hx => ?_⟩
  exact (center L.toMatrixLGroup).mul_mem (conj_fst_mem_center (D.le hx) hg)
    ((center L.toMatrixLGroup).inv_mem hg)

private theorem isKottwitzAut_of_mem_aut
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual)
    (hs : D.s ∈ D.dual) {g : ComplexGL L.n} (hg : g ∈ D.aut) : D.IsKottwitzAut g := by
  refine ⟨hg.1, ?_, ?_, ?_⟩
  · rw [Subgroup.conjAct_pointwise_smul_iff, Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · exact conj_mem_dual hg
    · intro hy
      simpa [mul_assoc] using conj_mem_dual (D.aut.inv_mem hg) hy
  · intro x hx
    have hnorm := Subgroup.conjAct_pointwise_smul_iff.mp hg.2.1
    have h := D.group.mul_mem ((Subgroup.mem_normalizer_iff.mp hnorm x).mp hx) (D.group.inv_mem hx)
    refine ⟨g * x.1 * g⁻¹ * x.1⁻¹, D.mem_dual_of_mem_group h (by simp), fun z _ => ?_⟩
    rw [inv_mul_cancel_right]
  · obtain ⟨z, hz, he⟩ := hg.2.2
    have hs' := D.s_mem_centerFixed hs
    have hgs : g * D.s * g⁻¹ ∈ D.centerFixed := by
      rw [he]
      exact D.centerFixed.mul_mem (D.center_le_centerFixed hC hz) hs'
    refine ⟨hs', hgs, ?_⟩
    apply congrArg ConnectedComponents.mk
    symm
    apply QuotientGroup.eq.mpr
    change D.s⁻¹ * (g * D.s * g⁻¹) ∈ center L.toMatrixLGroup
    have hc := Subgroup.mem_centralizer_iff.mp hz.2 D.s (D.dual_le hs)
    rwa [he, ← hc, inv_mul_cancel_left]

/-- The discrepancy between two lifts giving the same action on the dual
belongs to the dual as soon as its ambient centralizer does. -/
private theorem mem_group_of_same_action
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual)
    {x b : ComplexGL L.n × W} (hx : x ∈ L.group) (hb : b ∈ D.group) (hw : x.2 = b.2)
    (ha : ∀ z ∈ D.dual, x.1 * z * x.1⁻¹ = b.1 * z * b.1⁻¹) : x ∈ D.group := by
  have hc : b.1⁻¹ * x.1 ∈ L.dual :=
    mem_ambient_of_mem_group (L := L) (L.group.mul_mem (L.group.inv_mem (D.le hb)) hx)
      (by simp [hw])
  have hd : b.1⁻¹ * x.1 ∈ D.dual := by
    apply hC _ hc
    intro z hz
    calc
      _ = b.1⁻¹ * (b.1 * z * b.1⁻¹) * x.1 := by group
      _ = b.1⁻¹ * (x.1 * z * x.1⁻¹) * x.1 := by rw [ha z hz]
      _ = _ := by group
  change (b.1⁻¹ * x.1, (1 : W)) ∈ D.group at hd
  have h : b⁻¹ * x ∈ D.group := by
    change (b.1⁻¹ * x.1, b.2⁻¹ * x.2) ∈ D.group
    rwa [hw, inv_mul_cancel]
  simpa using D.group.mul_mem hb h

private theorem conj_mem_group_of_isKottwitzAut
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual)
    {g : ComplexGL L.n} (hg : D.IsKottwitzAut g)
    {x : ComplexGL L.n × W} (hx : x ∈ D.group) :
    (g, (1 : W)) * x * (g, (1 : W))⁻¹ ∈ D.group := by
  obtain ⟨y, hy, ha⟩ := hg.2.2.1 x hx
  have hg' : (g, (1 : W)) ∈ L.group := hg.1
  exact D.mem_group_of_same_action hC
    (L.group.mul_mem (L.group.mul_mem hg' (D.le hx)) (L.group.inv_mem hg'))
    (D.group.mul_mem (show (y, (1 : W)) ∈ D.group from hy) hx) (by simp) ha

/-- Since conjugation is over `W`, normalization of the kernel upgrades the
inclusion of the conjugate subgroup to equality. -/
private theorem normalize_group_of_isKottwitzAut
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual)
    {g : ComplexGL L.n} (hg : D.IsKottwitzAut g) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W g) • D.group = D.group := by
  rw [Subgroup.conjAct_pointwise_smul_iff, Subgroup.mem_normalizer_iff]
  intro x
  let b := (g, (1 : W))
  change x ∈ D.group ↔ b * x * b⁻¹ ∈ D.group
  refine ⟨fun hx => D.conj_mem_group_of_isKottwitzAut hC hg hx, fun hx => ?_⟩
  let y := b * x * b⁻¹
  have hw : y.2 = x.2 := by simp [y, b]
  have hy : b * y * b⁻¹ ∈ D.group := D.conj_mem_group_of_isKottwitzAut hC hg hx
  have hd : g * (x * y⁻¹).1 * g⁻¹ ∈ D.dual := by
    have hh : b * (x * y⁻¹) * b⁻¹ ∈ D.group := by
      rw [show b * (x * y⁻¹) * b⁻¹ = b * x * b⁻¹ * (b * y * b⁻¹)⁻¹ by group]
      exact D.group.mul_mem hx (D.group.inv_mem hy)
    exact D.mem_dual_of_mem_group hh (by simp [b, hw])
  have hn := Subgroup.conjAct_pointwise_smul_iff.mp hg.2.1
  have hv := (Subgroup.mem_normalizer_iff.mp hn (x * y⁻¹).1).mpr hd
  have hxy : x * y⁻¹ ∈ D.group := by
    change ((x * y⁻¹).1, (1 : W)) ∈ D.group at hv
    rwa [← show (x * y⁻¹).2 = 1 by simp [hw]] at hv
  simpa using D.group.mul_mem hxy (show y ∈ D.group from hx)

private theorem central_multiple_of_componentClass_eq [DiscreteTopology D.CenterQuotient]
    {x y : D.centerFixed} (h : D.componentClass x = D.componentClass y) :
    ∃ z ∈ center L.toMatrixLGroup, x.val = z * y.val := by
  have hq : (QuotientGroup.mk y : D.CenterQuotient) = QuotientGroup.mk x := by
    have hc := ConnectedComponents.coe_eq_coe'.mp h.symm
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hc
  have hz := QuotientGroup.eq.mp hq
  change y.val⁻¹ * x.val ∈ center L.toMatrixLGroup at hz
  refine ⟨_, hz, ?_⟩
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 y.val (D.dual_le y.property.1.1)
  rw [← hc, mul_inv_cancel_left]

/-- The group comparison only uses the containment of the centralizer of
`D.dual` in `D.dual`, membership of `s` in the ambient dual, and discreteness
of the fixed central quotient. -/
theorem isKottwitzAut_iff_mem_aut_of_centralizer [DiscreteTopology D.CenterQuotient]
    (hC : ∀ g ∈ L.dual, (∀ z ∈ D.dual, z * g = g * z) → g ∈ D.dual)
    (hs : D.s ∈ L.dual) (g : ComplexGL L.n) : D.IsKottwitzAut g ↔ g ∈ D.aut := by
  constructor
  · intro hg
    obtain ⟨_, _, h⟩ := hg.2.2.2
    exact ⟨hg.1, D.normalize_group_of_isKottwitzAut hC hg,
      D.central_multiple_of_componentClass_eq h⟩
  · exact D.isKottwitzAut_of_mem_aut hC (hC D.s hs fun _ hz => (D.commute_s_of_mem_dual hz).symm)

end EndoscopicDatum

/-- Kottwitz's three conditions characterize the automorphisms of a standard
elliptic endoscopic datum under the reductivity and finite action hypotheses. -/
theorem kottwitzAut : KottwitzAutStatement.{u} := by
  intro W _ _ L D hL hfin he g
  let : DiscreteTopology D.CenterQuotient := D.discrete_centerQuotient hL hfin he
  have hs := D.s_mem
  change D.s * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual at hs
  rw [inv_one, mul_one] at hs
  exact D.isKottwitzAut_iff_mem_aut_of_centralizer
    (fun _ hg hc => StandardOutKernel.mem_dual_of_commute hL D hg hc) hs g

end Langlands.Endoscopy.Data
