import Langlands.Endoscopy.GeometricTransfer.ArchFiberPartition

/-! # Geometric support under restriction to individual germs -/

noncomputable section
open Filter Set Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.GermPartition
universe u v w
variable {A : ArchOrbital.{u,v,w}} {ι : Type*} {S : Set A.X} {U : ι → Set A.X}
  (P : A.GermPartition S U)

/-- A selector can be realized modulo the joint germ kernel on each test by
multiplication, even if the selector itself was specified only on the quotient. -/
theorem select_test (i : ι) (f : A.tests.Test) :
    ∃ g : A.tests.Test, tsupport (A.value g) ⊆ tsupport (A.value f) ∧
      P.select i (A.proj f) - A.proj g ∈ A.germKernel S := by
  let V := {j | A.tests.eval j (P.select i (A.proj f)) = A.tests.eval j (A.proj f)}
  obtain ⟨m, b, hm, hb, mul⟩ := (P.piece i).cut V (P.keep i _)
  obtain ⟨g, hg, he⟩ := mul f
  refine ⟨g, ?_, ?_⟩
  · rw [show A.value g = m * A.value f from funext hg]
    exact tsupport_mul_subset_right
  rw [P.joint.germKernel_eq]
  apply Submodule.le_topologicalClosure
  apply eventually_iSup.mpr
  intro k
  by_cases h : k = i
  · subst k
    have ha : g - f ∈ A.away (U i) := by
      apply Set.disjoint_left.mpr
      intro x hx hxU
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
      filter_upwards [hm x hxU] with y hy
      rw [map_sub, Pi.sub_apply, hg, hy, one_mul, sub_self]
      rfl
    filter_upwards [P.keep i (A.proj f), (P.piece i).avoids (g - f) ha] with j hj hd
    rw [map_sub, hj, sub_eq_zero]
    rw [map_sub, sub_eq_zero] at hd
    exact hd.symm
  · filter_upwards [P.kill i k h (A.proj f)] with j hj
    rw [map_sub, hj, sub_eq_zero]
    change 0 = A.tests.orbital j g
    rw [he]
    by_cases hz : b j = 0
    · rw [hz, zero_mul]
    · have hv : j ∈ V := hb hz
      have hf : A.tests.orbital j f = 0 := Eq.trans (Eq.symm hv) hj
      rw [hf, mul_zero]

/-- Restricting to one germ preserves every additional support condition. -/
theorem component_supported (i : ι) (d : A.supported S) {B : Set A.X}
    (hd : d.val ∈ A.supported B) : (P.component i d).val ∈ A.supported B := by
  intro f hf
  obtain ⟨g, hg, h⟩ := P.select_test i f
  have hz : d.val (P.select i (A.proj f) - A.proj g) = 0 := A.mem_supported_iff.mp d.prop h
  rw [map_sub, sub_eq_zero] at hz
  rw [P.component_apply, hz]
  exact hd g (Disjoint.mono_left hg hf)

variable {κ : Type*} (orbit : κ → Set A.X)

theorem component_geometric (i : ι) (d : A.supported S) (hd : d.val ∈ A.geometric orbit) :
    (P.component i d).val ∈ A.geometric orbit := by
  obtain ⟨s, hs, h⟩ := hd
  exact ⟨s, hs, P.component_supported i d h⟩

variable [Fintype ι]

/-- The direct sum on forms with finite orbit support. -/
def geomEquiv : (∀ i, A.geomAt orbit (U i)) ≃ₗ[ℂ] A.geomAt orbit S where
  toFun d := ⟨(P.sumEquiv (fun i => ⟨(d i).val, (d i).prop.2⟩)).val, by
    refine ⟨?_, Subtype.property _⟩
    have he : (P.sumEquiv (fun i => ⟨(d i).val, (d i).prop.2⟩)).val = ∑ i, (d i).val := by
      apply ContinuousLinearMap.ext
      intro x
      rw [sum_apply, P.sumEquiv_apply]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => (d i).prop.1⟩
  invFun d i := ⟨(P.component i ⟨d.val, d.prop.2⟩).val,
    P.component_geometric orbit i ⟨d.val, d.prop.2⟩ d.prop.1, Subtype.property _⟩
  left_inv d := by
    funext i
    apply Subtype.ext
    exact congrArg (fun e : ∀ j, A.supported (U j) => (e i).val)
      (P.sumEquiv.symm_apply_apply (fun j => ⟨(d j).val, (d j).prop.2⟩))
  right_inv d := by
    apply Subtype.ext
    exact congrArg (fun e : A.supported S => e.val)
      (P.sumEquiv.apply_symm_apply ⟨d.val, d.prop.2⟩)
  map_add' d e := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [Submodule.coe_add, add_apply, sumEquiv_apply, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c d := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, smul_apply, sumEquiv_apply,
      Pi.smul_apply, Finset.smul_sum]

@[simp] theorem geomEquiv_apply (d : ∀ i, A.geomAt orbit (U i)) (x : A.Q) :
    (P.geomEquiv orbit d).val x = ∑ i, (d i).val x :=
  P.sumEquiv_apply (fun i => ⟨(d i).val, (d i).prop.2⟩) x

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.GermPartition
