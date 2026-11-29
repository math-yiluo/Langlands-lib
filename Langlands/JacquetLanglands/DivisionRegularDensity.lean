import Langlands.JacquetLanglands.RegularElliptic
import Langlands.JacquetLanglands.DivisionUnits
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.Algebra.ReducedCharpolyRegularElements
import Mathlib.Topology.Algebra.GroupWithZero
import Langlands.BruhatTits.Parabolic.ProperPointCompactnessAdapter

/-!
# Open units and dense regular elements in a division algebra over a local field

Every neighbourhood of a point of a nonarchimedean local field is infinite; the units of a
finite-dimensional division algebra `D` over such a field form an open subset of `D`; and, for
`D` central and the field of characteristic zero, every nonempty open set of units contains a
regular unit.
-/

noncomputable section

namespace Langlands.JacquetLanglands

open _root_.Topology Filter Langlands.CentralSimple

universe u

section Field

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- No point of a nonarchimedean local field is isolated. -/
theorem localField_nhdsNE_neBot (x : F) : (𝓝[≠] x).NeBot := by
  refine ⟨fun h => BruhatTits.localField_not_discreteTopology F ?_⟩
  have hx : IsOpen ({x} : Set F) := (isOpen_singleton_iff_punctured_nhds x).mpr h
  have h0 : IsOpen ({0} : Set F) := by
    convert hx.preimage (continuous_id.add_const x) using 1
    ext y
    simp
  exact discreteTopology_iff_isOpen_singleton_zero.mpr h0

/-- Every neighbourhood of a point of a nonarchimedean local field is infinite. -/
theorem localField_infinite_of_mem_nhds {x : F} {s : Set F} (hs : s ∈ 𝓝 x) : s.Infinite := by
  have := localField_nhdsNE_neBot F x
  exact infinite_of_mem_nhds x hs

end Field

section Division

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [TopologicalSpace D] [IsModuleTopology F D]

include F in
/-- The inclusion of the units of `D` is an open embedding. -/
theorem isOpenEmbedding_units_val : IsOpenEmbedding (Units.val : Dˣ → D) := by
  have := isTopologicalRing F D
  have := t2Space F D
  have := continuousInv₀_division F D
  refine ⟨Units.isEmbedding_val₀, ?_⟩
  have hrange : Set.range (Units.val : Dˣ → D) = {x | x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.ne_zero
    · intro hx
      exact ⟨Units.mk0 x hx, rfl⟩
  rw [hrange]
  exact isOpen_ne

variable [Algebra.IsCentral F D]

/-- Regular units are dense in `Dˣ` (characteristic zero). -/
theorem exists_isRegular_mem [CharZero F] {U : Set Dˣ} (hU : IsOpen U) {u₀ : Dˣ}
    (hu₀ : u₀ ∈ U) : ∃ g' ∈ U, IsRegular F D g' := by
  let J := ULift.{u} (Fin (Module.finrank F D))
  let b : Module.Basis J F D := (Module.finBasis F D).reindex Equiv.ulift.symm
  let e := coordinateHomeomorph F D b
  have hO : IsOpen (e.symm ⁻¹' ((Units.val : Dˣ → D) '' U)) :=
    ((isOpenEmbedding_units_val F D).isOpenMap U hU).preimage e.symm.continuous
  have hmem : e (u₀ : D) ∈ e.symm ⁻¹' ((Units.val : Dˣ → D) '' U) := by
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact ⟨u₀, hu₀, rfl⟩
  obtain ⟨S, hS, hSO⟩ := isOpen_pi_iff'.mp hO _ hmem
  obtain ⟨c, hc, hreg⟩ := exists_separable_reducedCharpoly_in_basis_box b S
    (fun j => localField_infinite_of_mem_nhds F ((hS j).1.mem_nhds (hS j).2))
  have hcS : c ∈ Set.pi Set.univ S := fun j _ => hc j
  obtain ⟨g', hg', hgv⟩ := hSO hcS
  refine ⟨g', hg', ?_⟩
  have hsum : e.symm c = ∑ j, c j • b j := by
    change b.equivFun.symm c = _
    rw [Module.Basis.equivFun_symm_apply]
  unfold IsRegular
  rw [hgv, hsum]
  exact hreg

end Division

end Langlands.JacquetLanglands
