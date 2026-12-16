import Langlands.Global.HermitianFrameCongruence
import Langlands.Global.HermitianNullChart

/-! # Compact open levels and the null-stabilizer measure -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ : AlgebraInvolution R D} {a : D} {I : AddSubgroup D}
local notation "V" => (D × D × D)
local notation "U" => frameUnitary σ a
local notation "N" => frameNullGroup σ a
local notation "L" => frameLineGroup σ a
local notation "S" => frameSkew σ

/-- The same weighted condition on the displacement of a line isometry. -/
def frameLineCongruence (h : IsFrameCongruenceLevel σ a I) : Subgroup L where
  carrier := {u | a * (u.val.val - 1) ∈ I}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change a * (u.val.val - 1) ∈ I at hu
    change a * (v.val.val - 1) ∈ I at hv
    change a * (u.val.val * v.val.val - 1) ∈ I
    have he : a * (u.val.val * v.val.val - 1) =
        a * (u.val.val - 1) * (v.val.val - 1) + (a * (u.val.val - 1) + a * (v.val.val - 1)) := by
      noncomm_ring
    rw [he]
    exact I.add_mem (h.weighted hu hv) (I.add_mem hu hv)
  inv_mem' {u} hu := by
    have he : σ u.val.val * a = a * (↑u.val⁻¹ : D) := by
      have hs : σ u.val.val * a * u.val.val = a := u.property
      exact (Units.eq_mul_inv_iff_mul_eq u.val).mpr hs
    change a * (u.val.val - 1) ∈ I at hu
    change a * ((↑u.val⁻¹ : D) - 1) ∈ I
    simpa only [map_sub, σ.apply_one, sub_mul, one_mul, he, mul_sub, mul_one] using
      h.adjoint_mem hu

variable (h : IsFrameCongruenceLevel σ a I)

theorem mem_frameLineCongruence (u : L) :
    u ∈ frameLineCongruence h ↔ a * (u.val.val - 1) ∈ I := Iff.rfl

section Topology
variable [TopologicalSpace D] [IsTopologicalRing D]

theorem isCompact_frameShift (ha : IsUnit a) (hc : IsCompact (I : Set D)) :
    IsCompact {x : D | a * x ∈ I} := by
  have he : {x : D | a * x ∈ I} = (fun y => (↑ha.unit⁻¹ : D) * y) '' (I : Set D) := by
    ext x
    constructor
    · exact fun hx => ⟨a * x, hx, ha.unit.inv_mul_cancel_left x⟩
    · rintro ⟨y,hy,rfl⟩
      change ha.unit.val * ((↑ha.unit⁻¹ : D) * y) ∈ I
      rwa [ha.unit.mul_inv_cancel_left]
  rw [he]
  exact hc.image (continuous_const.mul continuous_id)

theorem isCompact_frameCongruenceLattice (ha : IsUnit a) (hc : IsCompact (I : Set D)) :
    IsCompact (frameCongruenceLattice a I : Set V) :=
  (isCompact_frameShift ha hc).prod (hc.prod hc)

theorem isOpen_frameCongruenceLattice (a : D) (ho : IsOpen (I : Set D)) :
    IsOpen (frameCongruenceLattice a I : Set V) :=
  (ho.preimage (continuous_const.mul continuous_id)).prod (ho.prod ho)

theorem isOpen_frameLineCongruence (ho : IsOpen (I : Set D)) :
    IsOpen (frameLineCongruence h : Set L) :=
  ho.preimage (continuous_const.mul ((Units.continuous_val.comp continuous_subtype_val).sub
    continuous_const))

variable [TopologicalSpace R] [IsModuleTopology R D]

theorem isOpen_frameCongruenceSubgroup (ho : IsOpen (I : Set D)) :
    IsOpen (frameCongruenceSubgroup h : Set U) := by
  have step (x : V) : IsOpen {g : U | g.val x - x ∈ frameCongruenceLattice a I} :=
    (isOpen_frameCongruenceLattice a ho).preimage
      ((continuous_frameUnitary_eval σ a x).sub continuous_const)
  exact (step (1,0,0)).inter ((step (0,1,0)).inter (step (0,0,1)))

variable [T2Space D]

theorem isCompact_frameLineCongruence (ha : IsUnit a) (hc : IsCompact (I : Set D))
    (ho : IsOpen (I : Set D)) : IsCompact (frameLineCongruence h : Set L) := by
  let C := (fun x : D => x + 1) '' {x | a * x ∈ I}
  have hC : IsCompact C := (isCompact_frameShift ha hc).image (continuous_id.add continuous_const)
  have hE := Units.isClosedEmbedding_embedProduct.comp
    (isClosed_frameLineGroup σ a).isClosedEmbedding_subtypeVal
  have hK := hE.isCompact_preimage (hC.prod (hC.image MulOpposite.opHomeomorph.continuous))
  apply hK.of_isClosed_subset ((frameLineCongruence h).isClosed_of_isOpen
    (isOpen_frameLineCongruence h ho))
  have step (u : L) (hu : u ∈ frameLineCongruence h) : u.val.val ∈ C :=
    ⟨u.val.val - 1, hu, sub_add_cancel _ _⟩
  exact fun u hu => ⟨step u hu,_,step u⁻¹ ((frameLineCongruence h).inv_mem hu),rfl⟩

variable [IsTopologicalRing R] [T2Space R] [Module.Finite R D] [Module.Free R D]

omit [T2Space D] in
theorem isCompact_frameCongruenceSubgroup (ha : IsUnit a) (hc : IsCompact (I : Set D))
    (ho : IsOpen (I : Set D)) : IsCompact (frameCongruenceSubgroup h : Set U) := by
  have hC (x : V) : IsCompact {v : V | v - x ∈ frameCongruenceLattice a I} := by
    exact (Homeomorph.subRight x).isCompact_preimage.mpr (isCompact_frameCongruenceLattice ha hc)
  have hb : HasPointwiseCompactBounds σ a (frameCongruenceSubgroup h) := by
    intro x
    let F := fun z : V × V × V => frameRight x.1 z.1 +
      (frameRight x.2.1 z.2.1 + frameRight x.2.2 z.2.2)
    have hf : Continuous F := by unfold F frameRight; fun_prop
    refine ⟨_, ((hC (1,0,0)).prod ((hC (0,1,0)).prod (hC (0,0,1)))).image hf, ?_⟩
    intro g hg
    exact ⟨(g.val (1,0,0),g.val (0,1,0),g.val (0,0,1)), hg,
      (frameUnitary_columns σ a ha g x).symm⟩
  obtain ⟨K,hK,hsub⟩ := exists_compact_frameUnitary σ a ha hb
  exact hK.of_isClosed_subset ((frameCongruenceSubgroup h).isClosed_of_isOpen
    (isOpen_frameCongruenceSubgroup h ho)) hsub

end Topology

section Measure
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ]
    [SecondCountableTopology D]

/-- In the triangular measure the null cut has separated line, shift and skew factors. -/
theorem frameCongruenceSubgroup_null_mass (ha : IsUnit a) (c : R) (hc : c + c = 1)
    (half : ∀ {x y : D}, x ∈ I → a * y ∈ I → c • (x * y) ∈ I)
    (ρ : Measure L) (dp : Measure D) (ds : Measure S) [SFinite dp] [SFinite ds] :
    triangularGroupMeasure (frameNullChart σ a ha h.symm c hc) ρ dp ds
      ((N).subtype ⁻¹' (frameCongruenceSubgroup h : Set U)) =
    ρ (frameLineCongruence h) * (dp {x | a * x ∈ I} * ds {s | s.val ∈ I}) := by
  let e := frameNullChart σ a ha h.symm c hc
  have he : (N).subtype ⁻¹' (frameCongruenceSubgroup h : Set U) =
      e ⁻¹' ((frameLineCongruence h : Set L) ×ˢ {x | a * x ∈ I} ×ˢ {s : S | s.val ∈ I}) := by
    ext g
    exact frameCongruenceSubgroup_null h ha c hc half g
  rw [he]
  exact triangularGroupMeasure_box e ρ dp ds _ _ _

end Measure
end Langlands.Global.WeilSiegel
