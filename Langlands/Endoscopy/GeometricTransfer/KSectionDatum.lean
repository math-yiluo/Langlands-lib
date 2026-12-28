import Langlands.Endoscopy.Data.Basic

/-! # A matrix endoscopic datum from a section and a twisted element -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Parameter Data
universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

/-- A splitting in the ambient L-group and a twisted element satisfying
the conjugation equation on that splitting. -/
structure MatrixSection (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) where
  c : W →* ComplexGL L.n
  continuous : Continuous c
  mem : ∀ w, (c w, w) ∈ L.group
  s : ComplexGL L.n
  s_mem : s * L.twist⁻¹ ∈ L.dual
  cocycle : W → ComplexGL L.n
  isCocycle : IsCocycle L.toMatrixLGroup cocycle
  cohomologous : Cohomologous L.toMatrixLGroup a cocycle
  conj : ∀ w, s * c w = cocycle w * c w * s

namespace MatrixSection
variable (S : MatrixSection L a)

def centralizer : Subgroup (ComplexGL L.n) where
  carrier := {g | g ∈ L.dual ∧ S.s * g = g * S.s}
  one_mem' := ⟨L.dual.one_mem, by rw [mul_one, one_mul]⟩
  mul_mem' := fun hx hy => ⟨L.dual.mul_mem hx.1 hy.1, by
    rw [← mul_assoc, hx.2, mul_assoc, hy.2, mul_assoc]⟩
  inv_mem' := fun hx => ⟨L.dual.inv_mem hx.1, (show Commute S.s _ from hx.2).inv_right⟩

/-- Identity component of the centralizer of `s` inside the ambient dual group. -/
def kernel : Subgroup (ComplexGL L.n) :=
  (Subgroup.connectedComponentOfOne S.centralizer).map S.centralizer.subtype

theorem kernel_eq : (S.kernel : Set (ComplexGL L.n)) =
    connectedComponentIn (S.centralizer : Set (ComplexGL L.n)) 1 := by
  rw [connectedComponentIn_eq_image S.centralizer.one_mem]
  rfl

theorem kernel_le : S.kernel ≤ S.centralizer := by
  rintro _ ⟨z, _, rfl⟩
  exact z.property

private theorem normalize (w : W) {x : ComplexGL L.n} (hx : x ∈ S.centralizer) :
    S.c w * x * (S.c w)⁻¹ ∈ S.centralizer := by
  have h : S.c w * x * (S.c w)⁻¹ ∈ L.dual := by
    have h' := L.group.mul_mem (L.group.mul_mem (S.mem w)
      (show (x, (1 : W)) ∈ L.group from hx.1)) (L.group.inv_mem (S.mem w))
    change (S.c w * x * (S.c w)⁻¹, w * 1 * w⁻¹) ∈ L.group at h'
    rwa [mul_one, mul_inv_cancel] at h'
  refine ⟨h, ?_⟩
  let y := S.c w * x * (S.c w)⁻¹
  have hz : y * S.cocycle w = S.cocycle w * y := (S.isCocycle.2.1 w).2 _ h
  have hy : y * S.c w = S.c w * x := inv_mul_cancel_right _ _
  change S.s * y = y * S.s
  apply mul_right_cancel (b := S.c w)
  rw [mul_assoc, hy, ← mul_assoc, S.conj, mul_assoc, hx.2, ← mul_assoc,
    mul_assoc (S.cocycle w) (S.c w) x, ← hy, ← mul_assoc (S.cocycle w), ← hz]
  simp only [mul_assoc, S.conj]

theorem kernel_conj (w : W) {x : ComplexGL L.n} (hx : x ∈ S.kernel) :
    S.c w * x * (S.c w)⁻¹ ∈ S.kernel := by
  let f := fun g : ComplexGL L.n => S.c w * g * (S.c w)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 1 = 1 := by simp [f]
  have hm : f '' (S.centralizer : Set _) ⊆ (S.centralizer : Set _) := by
    rintro _ ⟨z, hz, rfl⟩
    exact S.normalize w hz
  have hc := hf.continuousOn.mapsTo_connectedComponentIn S.centralizer.one_mem
  rw [he, ← S.kernel_eq] at hc
  exact (show f x ∈ (S.kernel : Set _) by rw [S.kernel_eq]; exact connectedComponentIn_mono _ hm (hc hx))

/-- The subgroup with fibre over `w` equal to the kernel times the chosen section. -/
def group : Subgroup (ComplexGL L.n × W) where
  carrier := {p | p.1 * (S.c p.2)⁻¹ ∈ S.kernel}
  one_mem' := by change 1 * (S.c 1)⁻¹ ∈ S.kernel; simp
  mul_mem' := by
    intro x y hx hy
    change x.1 * y.1 * (S.c (x.2 * y.2))⁻¹ ∈ S.kernel
    have h := S.kernel.mul_mem hx (S.kernel_conj x.2 hy)
    rw [map_mul, mul_inv_rev]
    convert h using 1
    group
  inv_mem' := by
    intro x hx
    change x.1⁻¹ * (S.c x.2⁻¹)⁻¹ ∈ S.kernel
    have h := S.kernel_conj x.2⁻¹ (S.kernel.inv_mem hx)
    rw [map_inv] at h ⊢
    convert h using 1
    group

theorem mem_group (p : ComplexGL L.n × W) : p ∈ S.group ↔ p.1 * (S.c p.2)⁻¹ ∈ S.kernel := Iff.rfl

theorem section_mem (w : W) : (S.c w, w) ∈ S.group := by
  rw [mem_group]
  simp

theorem le : S.group ≤ L.group := by
  rintro ⟨x, w⟩ hx
  have h : (x * (S.c w)⁻¹, (1 : W)) ∈ L.group := (S.kernel_le hx).1
  have h' := L.group.mul_mem h (S.mem w)
  change (x * (S.c w)⁻¹ * S.c w, 1 * w) ∈ L.group at h'
  rwa [one_mul, inv_mul_cancel_right] at h'

/-- Relative closedness only uses the commutation equation inside the dual group. -/
theorem closed : IsClosed {p : L.group | (p : ComplexGL L.n × W) ∈ S.group} := by
  obtain ⟨V, hV, he⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp
    (isClosed_connectedComponent (x := (1 : S.centralizer)))
  let f : L.group → ComplexGL L.n := fun p => p.val.1 * (S.c p.val.2)⁻¹
  have hf : Continuous f := (continuous_subtype_val.fst).mul
    (S.continuous.comp continuous_subtype_val.snd).inv
  have eq : {p : L.group | (p : ComplexGL L.n × W) ∈ S.group} =
      {p | S.s * f p = f p * S.s} ∩ (f ⁻¹' V) := by
    ext p
    have h : f p ∈ L.dual := by
      have h' := L.group.mul_mem p.property (L.group.inv_mem (S.mem p.val.2))
      change (f p, p.val.2 * (p.val.2)⁻¹) ∈ L.group at h'
      rwa [mul_inv_cancel] at h'
    change f p ∈ S.kernel ↔ S.s * f p = f p * S.s ∧ f p ∈ V
    constructor
    · rintro ⟨z, hz, e⟩
      change z.val = f p at e
      rw [← e]
      exact ⟨z.property.2, (Set.ext_iff.mp he z).mpr hz⟩
    · rintro ⟨hc, hv⟩
      refine ⟨⟨f p, h, hc⟩, ?_, rfl⟩
      change (⟨f p, h, hc⟩ : S.centralizer) ∈ connectedComponent (1 : S.centralizer)
      rw [← he]
      exact hv
  rw [eq]
  exact (isClosed_eq (continuous_const.mul hf) (hf.mul continuous_const)).inter (hV.preimage hf)

def datum (hs : Module.End.IsSemisimple (Matrix.toLin' S.s.val)) : EndoscopicDatum L a where
  group := S.group
  le := S.le
  isClosed := S.closed
  s := S.s
  s_mem := S.s_mem
  semisimple := hs
  dual_eq := by
    change {g | (g, (1 : W)) ∈ S.group} = connectedComponentIn (S.centralizer : Set _) 1
    rw [← S.kernel_eq]
    ext g
    change g * (S.c 1)⁻¹ ∈ S.kernel ↔ g ∈ S.kernel
    rw [map_one, inv_one, mul_one]
  split := ⟨S.c.prod (MonoidHom.id W), S.continuous.prodMk continuous_id, fun w => ⟨S.section_mem w, rfl⟩⟩
  cocycle := S.cocycle
  isCocycle := S.isCocycle
  cohomologous := S.cohomologous
  conj := by
    rintro ⟨x, w⟩ hx
    apply Prod.ext
    · change S.s * x * S.s⁻¹ = S.cocycle w * x
      let y := x * (S.c w)⁻¹
      have hy : y ∈ S.centralizer := S.kernel_le hx
      have he : S.s * y = y * S.s := hy.2
      have hz : y * S.cocycle w = S.cocycle w * y := (S.isCocycle.2.1 w).2 _ hy.1
      have h : y * S.c w = x := inv_mul_cancel_right _ _
      rw [mul_inv_eq_iff_eq_mul, ← h, ← mul_assoc, he, mul_assoc y S.s, S.conj,
        ← mul_assoc y, ← mul_assoc y, hz]
      simp only [mul_assoc]
    · change 1 * w * (1 : W)⁻¹ = 1 * w
      rw [inv_one, mul_one]

end MatrixSection
end Langlands.Endoscopy.GeometricTransfer
