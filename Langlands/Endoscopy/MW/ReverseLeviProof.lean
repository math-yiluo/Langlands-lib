import Langlands.Endoscopy.MW.ReverseLevi
import Mathlib.Tactic.Group

/-! # Restriction of a matrix datum by the reverse centralizer construction -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}

theorem parameterTwist (E : EndoscopicDatum L a) : ParameterTwist E := by
  let s := (E.s, (1 : W))
  let t := (L.twist, (1 : W))
  have hd : s * t⁻¹ ∈ L.group := by
    have h : (E.s * L.twist⁻¹, (1 : W)) ∈ L.group := E.s_mem
    simpa [s, t, Prod.mk_mul_mk] using h
  constructor
  · intro x hx
    change s * x * s⁻¹ ∈ L.group
    rw [show s * x * s⁻¹ = s * t⁻¹ * (t * x * t⁻¹) * (s * t⁻¹)⁻¹ by group]
    exact L.group.mul_mem (L.group.mul_mem hd (L.twist_conj x hx)) (L.group.inv_mem hd)
  · intro x hx
    change s⁻¹ * x * s ∈ L.group
    rw [show s⁻¹ * x * s = t⁻¹ * ((s * t⁻¹)⁻¹ * x * (s * t⁻¹)) * t by group]
    exact L.twist_conj_inv _ (L.group.mul_mem (L.group.mul_mem (L.group.inv_mem hd) hx) hd)

namespace DatumLevi
variable (C : DatumLevi E)

private theorem fixed_mem {g : ComplexGL L.n} (hg : g ∈ fixedCenterComponent C.group) :
    (g, (1 : W)) ∈ C.group ∧ ∀ x ∈ C.group, x.1 * g = g * x.1 :=
  connectedComponentIn_subset
    {y | (y, (1 : W)) ∈ C.group ∧ ∀ x ∈ C.group, x.1 * y = y * x.1} 1 hg

theorem le_reverse : C.group ≤ C.reverseGroup := by
  intro x hx
  refine ⟨E.le (C.le hx), Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro g hg
  exact ((C.fixed_mem hg).2 x hx).symm

theorem parameter_centralizes : E.s ∈ Subgroup.centralizer (fixedCenterComponent C.group) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro g hg
  exact (E.commute_s_of_mem_dual (C.le (C.fixed_mem hg).1)).symm

theorem reverse_space_iff (x : ComplexGL L.n × W) :
    x ∈ C.reverseSpace ↔ x * (E.s, (1 : W))⁻¹ ∈ C.reverseGroup := by
  have hd : (E.s * L.twist⁻¹, (1 : W)) ∈ L.group := E.s_mem
  have h : x * (E.s, (1 : W))⁻¹ * (E.s * L.twist⁻¹, (1 : W)) =
      (x.1 * L.twist⁻¹, x.2) := by
    apply Prod.ext <;> simp [mul_assoc]
  change _ ∧ _ ↔ x * (E.s, (1 : W))⁻¹ ∈ L.group ∧ x.1 * E.s⁻¹ ∈ Subgroup.centralizer (fixedCenterComponent C.group)
  rw [← h, L.group.mul_mem_cancel_right hd,
    Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ C.parameter_centralizes)]

private theorem factor {x : ComplexGL L.n × W} (hx : x ∈ E.group) :
    ∃ g ∈ E.dual, ∃ m ∈ C.group, x = (g, (1 : W)) * m := by
  obtain ⟨c, _, hc⟩ := C.split
  obtain ⟨hm, he⟩ := hc x.2
  have e : ((x * (c x.2)⁻¹).1, (1 : W)) = x * (c x.2)⁻¹ := by
    apply Prod.ext
    · rfl
    · simp [he]
  refine ⟨(x * (c x.2)⁻¹).1, ?_, _, hm, ?_⟩
  · change ((x * (c x.2)⁻¹).1, (1 : W)) ∈ E.group
    rw [e]
    exact E.group.mul_mem hx (E.group.inv_mem (C.le hm))
  · rw [e, inv_mul_cancel_right]

theorem reverse_intersection : E.group ⊓ C.reverseGroup = C.group := by
  refine le_antisymm ?_ (le_inf C.le C.le_reverse)
  rintro x ⟨hx, hxr⟩
  obtain ⟨g, hg, m, hm, rfl⟩ := C.factor hx
  have hr := (C.reverseGroup.mul_mem_cancel_right (C.le_reverse hm)).mp hxr
  exact C.group.mul_mem ((C.dual g).mpr ⟨hg, hr.2⟩) hm

theorem product : (E.group : Set _) = dualProduct L E.s C.group := by
  ext x
  simp only [dualProduct, Set.mem_ofPred_eq, ← E.dual_eq]
  constructor
  · exact C.factor
  · rintro ⟨g, hg, m, hm, rfl⟩
    exact E.group.mul_mem hg (C.le hm)

variable (hc : IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup})

def reverse (hc : IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup}) :
    DualSubgroup (parameterTwist E).model where
  group := C.reverseGroup
  le := inf_le_left
  connected := hc
  stable x hx := by
    let Z := Subgroup.centralizer (fixedCenterComponent C.group)
    exact ⟨(parameterTwist E).stable x hx.1, Z.mul_mem
      (Z.mul_mem C.parameter_centralizes hx.2) (Z.inv_mem C.parameter_centralizes)⟩
  stable_inv x hx := by
    let Z := Subgroup.centralizer (fixedCenterComponent C.group)
    exact ⟨(parameterTwist E).stable_inv x hx.1, Z.mul_mem
      (Z.mul_mem (Z.inv_mem C.parameter_centralizes) hx.2) C.parameter_centralizes⟩

private theorem fixed_joint : fixedCenterComponent C.group ⊆ (C.reverse hc).jointCenter := by
  intro g hg
  have hm := C.le_reverse (C.fixed_mem hg).1
  refine ⟨⟨⟨hm, Subgroup.mem_centralizer_iff.mpr ?_⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩,
    Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  · intro y hy
    exact (Subgroup.mem_centralizer_iff.mp hy.2 g hg).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact (Subgroup.mem_centralizer_iff.mp hx.2 g hg).symm
  · exact Subgroup.mem_centralizer_iff.mp C.parameter_centralizes g hg

private theorem component_le {A : Set (ComplexGL L.n)}
    (h : A ⊆ (C.reverse hc).model.dual) (h' : ∀ g ∈ A, E.s * g = g * E.s) :
    connectedComponentIn A 1 ⊆ {g | (g, (1 : W)) ∈ C.group} := by
  have he : connectedComponentIn A 1 ⊆ (E.dual : Set _) := by
    change _ ⊆ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ E.group}
    rw [E.dual_eq]
    exact connectedComponentIn_mono 1 fun g hg => ⟨(h hg).1, h' g hg⟩
  intro g hg
  exact (C.dual g).mpr ⟨he hg, (h (connectedComponentIn_subset A 1 hg)).2⟩

theorem joint_eq : connectedComponentIn ((C.reverse hc).jointCenter : Set (ComplexGL L.n)) 1 =
    fixedCenterComponent C.group := by
  apply Set.Subset.antisymm
  · have ho : (1 : ComplexGL L.n) ∈ (C.reverse hc).jointCenter := Subgroup.one_mem _
    have h := C.component_le hc (A := (C.reverse hc).jointCenter) (fun _ hg => hg.1.1.1)
      (fun _ hg => (Subgroup.mem_centralizer_singleton_iff.mp hg.2).symm)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ho) ?_
    intro g hg
    have hm : g ∈ (C.reverse hc).jointCenter := connectedComponentIn_subset _ 1 hg
    exact ⟨h hg, fun x hx => Subgroup.mem_centralizer_iff.mp hm.1.2 _ ⟨x, C.le_reverse hx, rfl⟩⟩
  · have ho : (1 : ComplexGL L.n) ∈ fixedCenterComponent C.group :=
      mem_connectedComponentIn ⟨C.group.one_mem, fun x _ => by simp⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn ho (C.fixed_joint hc)

theorem isJoint : (C.reverse hc).IsJointLevi := by
  unfold DualSubgroup.IsJointLevi
  rw [C.joint_eq hc]
  rfl

private theorem center_le : center L.toMatrixLGroup ≤ center (C.reverse hc).model.toMatrixLGroup := by
  intro z hz
  refine ⟨⟨hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
  · intro g hg
    exact Subgroup.mem_centralizer_iff.mp hz.2 g (E.le (C.le (C.fixed_mem hg).1))
  · intro g hg
    exact Subgroup.mem_centralizer_iff.mp hz.2 g hg.1

private theorem closed : IsClosed {x : C.reverseGroup | x.val ∈ C.group} := by
  let i : C.reverseGroup → L.group := fun x => ⟨x.val, x.property.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have e : {x : C.reverseGroup | x.val ∈ C.group} =
      i ⁻¹' {x : L.group | x.val ∈ E.group} := by
    ext x
    change x.val ∈ C.group ↔ x.val ∈ E.group
    rw [← C.reverse_intersection]
    exact and_iff_left x.property
  rw [e]
  exact E.isClosed.preimage hi

private theorem dual_eq : {g | (g, (1 : W)) ∈ C.group} =
    connectedComponentIn {g | g ∈ (C.reverse hc).model.dual ∧ E.s * g = g * E.s} 1 := by
  apply Set.Subset.antisymm
  · refine C.connected.isPreconnected.subset_connectedComponentIn C.group.one_mem ?_
    exact fun _ hg => ⟨C.le_reverse hg, E.commute_s_of_mem_dual (C.le hg)⟩
  · exact C.component_le hc (fun _ hg => hg.1) (fun _ hg => hg.2)

/-- Restrict the given matrix datum to the commutant of the connected fixed center. -/
def restriction (hc : IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup}) :
    EndoscopicDatum (C.reverse hc).model a where
  group := C.group
  le := C.le_reverse
  isClosed := C.closed
  s := E.s
  s_mem := by
    change E.s * E.s⁻¹ ∈ (C.reverse hc).model.dual
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  semisimple := E.semisimple
  dual_eq := C.dual_eq hc
  split := C.split
  cocycle := E.cocycle
  isCocycle := ⟨E.isCocycle.1, fun w => C.center_le hc (E.isCocycle.2.1 w),
    fun x hx => E.isCocycle.2.2 x hx.1⟩
  cohomologous := by
    obtain ⟨z, hz, h⟩ := E.cohomologous
    exact ⟨z, C.center_le hc hz, fun x hx => h x hx.1⟩
  conj x hx := E.conj x (C.le hx)

theorem restriction_elliptic : (C.restriction hc).IsElliptic := by
  intro g hg
  have h : g ∈ fixedCenterComponent C.group := by
    refine connectedComponentIn_mono 1 ?_ hg
    rintro y ⟨hy, h⟩
    exact ⟨hy, fun x hx => congrArg Prod.fst (h x hx).symm⟩
  exact (C.fixed_joint hc h).1.1

end DatumLevi

theorem reverseLevi : ReverseLeviStatement.{u} := by
  intro W _ _ L a E
  refine ⟨parameterTwist E, fun C => ⟨C.reverse_intersection, ?_,
    ⟨E.s_mem, C.parameter_centralizes⟩, C.reverse_space_iff, C.product, ?_⟩⟩
  · intro w
    obtain ⟨c, _, h⟩ := C.split
    exact ⟨_, C.le_reverse (h w).1, (h w).2⟩
  · intro hc
    exact ⟨C.reverse hc, rfl, C.isJoint hc, C.joint_eq hc, C.restriction hc,
      rfl, rfl, rfl, C.restriction_elliptic hc⟩

end Langlands.Endoscopy.MW
