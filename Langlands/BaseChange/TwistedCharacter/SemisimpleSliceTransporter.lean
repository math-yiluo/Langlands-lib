import Langlands.BaseChange.TwistedCharacter.SemisimpleClopenDomain

/-! # Transporters between nearby points of a semisimple slice -/

noncomputable section

namespace Langlands.BaseChange

open ContinuousLinearMap Function Set
open scoped _root_.Topology

variable {F R : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing R] [NormedAlgebra F R]
  [FiniteDimensional F R] (α : R ≃ₐ[F] R)

local notation "S" => adjointFixedAlgebra α

/-- The operator whose kernel consists of the intertwiners from `u` to `v`
for the action twisted by `α`. -/
def sliceIntertwiner (u v : S) : R →L[F] R :=
  mulLeftRight F R 1 u.val - (mulLeftRight F R v.val 1).comp α.toLinearMap.toContinuousLinearMap

@[simp] theorem sliceIntertwiner_apply (u v : S) (x : R) :
    sliceIntertwiner α u v x = x * u.val - v.val * α x := by
  simp [sliceIntertwiner, mulLeftRight_apply]

variable [CompleteSpace R]

/-- For a semisimple automorphism, all intertwiners between two sufficiently
nearby fixed-algebra points lie in the fixed algebra. -/
theorem exists_sliceIntertwinerNeighborhood (hα : Module.End.IsSemisimple α.toLinearMap) :
    ∃ U : Set S, IsOpen U ∧ 1 ∈ U ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ x : R, x * u.val = v.val * α x → α x = x := by
  obtain ⟨q, _, hq, hrange, _⟩ := exists_semisimpleSliceChart α hα
  let Q : R →L[F] q :=
    (q.projectionOnto (adjointFixedAlgebra α).toSubmodule hq.symm).toContinuousLinearMap
  let T (p : S × S) : q →L[F] q :=
    Q.comp ((sliceIntertwiner α p.1 p.2).comp q.subtype.toContinuousLinearMap)
  have hQ (z : q) : Q z.val = z := Submodule.projectionOnto_apply_left hq.symm z
  have hQs (z : S) : Q z.val = 0 := Submodule.projectionOnto_apply_right hq.symm z
  have hker (z : q) (hz : T (1, 1) z = 0) : z = 0 := by
    have hmem : z.val - α z.val ∈ q := by
      apply Eq.mpr (congrArg (fun b : Submodule F R => z.val - α z.val ∈ b) hrange)
      exact ⟨z.val, rfl⟩
    have he : T (1, 1) z = ⟨z.val - α z.val, hmem⟩ := by
      change Q (sliceIntertwiner α 1 1 z.val) = _
      rw [sliceIntertwiner_apply, Subalgebra.coe_one, mul_one, one_mul]
      exact hQ ⟨z.val - α z.val, hmem⟩
    have hfix : α z.val = z.val := by
      rw [he] at hz
      exact (sub_eq_zero.mp (congrArg Subtype.val hz : z.val - α z.val = 0)).symm
    exact Subtype.ext (Submodule.disjoint_def.mp hq.disjoint z.val hfix z.property)
  have hdet (p : S × S) : (T p).det ≠ 0 ↔ Injective (T p) := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  have hTc : Continuous T := by
    have h₁ : Continuous fun p : S × S => mulLeftRight F R 1 p.1.val :=
      (mulLeftRight F R 1).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous fun p : S × S => mulLeftRight F R p.2.val 1 :=
      ((mulLeftRight F R).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).clm_apply continuous_const
    have hD : Continuous (fun p : S × S => sliceIntertwiner α p.1 p.2) :=
      h₁.sub (h₂.clm_comp continuous_const)
    exact continuous_const.clm_comp (hD.clm_comp continuous_const)
  have hO : IsOpen {p : S × S | (T p).det ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage (ContinuousLinearMap.continuous_det.comp hTc)
  have hinj : Injective (T (1, 1)) :=
    (injective_iff_map_eq_zero (T (1, 1)).toLinearMap).2 hker
  obtain ⟨U, V, hU, h1U, hV, h1V, hUV⟩ :=
    mem_nhds_prod_iff'.mp (hO.mem_nhds ((hdet (1, 1)).mpr hinj))
  refine ⟨U ∩ V, hU.inter hV, ⟨h1U, h1V⟩, fun u hu v hv x hx => ?_⟩
  obtain ⟨⟨b, z⟩, hsplit⟩ :=
    ((adjointFixedAlgebra α).toSubmodule.prodEquivOfIsCompl q hq).surjective x
  change b.val + z.val = x at hsplit
  have hb : Q (sliceIntertwiner α u v b.val) = 0 := by
    have hfix : α b.val = b.val := b.property
    rw [sliceIntertwiner_apply, hfix]
    let bS : S := ⟨b.val, b.property⟩
    exact hQs (bS * u - v * bS)
  have hz : T (u, v) z = 0 := by
    change Q (sliceIntertwiner α u v z.val) = 0
    calc
      _ = Q (sliceIntertwiner α u v (b.val + z.val)) := by
        rw [map_add, map_add, hb, zero_add]
      _ = 0 := by rw [hsplit, sliceIntertwiner_apply, hx, sub_self, map_zero]
  have hz0 : z = 0 := ((hdet (u, v)).mp (hUV ⟨hu.1, hv.2⟩)) (hz.trans (map_zero _).symm)
  rw [hz0, Submodule.coe_zero, add_zero] at hsplit
  exact hsplit ▸ (b.property : α b.val = b.val)

end Langlands.BaseChange
