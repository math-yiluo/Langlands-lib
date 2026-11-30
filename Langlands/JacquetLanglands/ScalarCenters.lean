import Langlands.JacquetLanglands.MatchingCentralizers
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The scalar centers on the two sides of local Jacquet–Langlands -/

noncomputable section

namespace Langlands.JacquetLanglands

open _root_.Topology

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {n : ℕ}

/-- The center of the positive-rank split group is the group of scalar units. -/
def splitScalarCenter (hn : 0 < n) : Fˣ ≃ₜ* Subgroup.center (GeneralLinear n F) := by
  let f := GeneralLinear.scalarToCenter (R := F) (n := n)
  have hi : Function.Injective f := fun a b h =>
    (GeneralLinear.scalarEmbedding (R := F) hn).injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro z
    have hz := (congrArg (fun H : Subgroup (GeneralLinear n F) => z.val ∈ H)
      Matrix.GeneralLinearGroup.center_eq_range_scalar).mp z.property
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, Subtype.ext ha⟩
  let e := MulEquiv.ofBijective f ⟨hi, hs⟩
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (GeneralLinear.scalarContinuous (R := F) (n := n)).continuous.subtype_mk _
  · let i : Fin n := ⟨0, hn⟩
    have he (z : Subgroup.center (GeneralLinear n F)) : (e.symm z : F) = z.val i i := by
      have h := congrArg Subtype.val (e.apply_symm_apply z)
      change GeneralLinear.scalar (e.symm z) = z.val at h
      rw [← h]
      change (e.symm z : F) = Matrix.scalar (Fin n) (e.symm z : F) i i
      simp [Matrix.scalar_apply]
    have hc : Continuous (fun z : Subgroup.center (GeneralLinear n F) => (e.symm z : F)) :=
      ((GeneralLinear.entry i i).continuous.comp continuous_subtype_val).congr
        (fun z => (he z).symm)
    refine Units.continuous_iff.2 ⟨hc, ?_⟩
    exact (hc.comp continuous_inv).congr (fun z => congrArg Units.val (e.symm.map_inv z))

@[simp]
theorem splitScalarCenter_val (hn : 0 < n) (a : Fˣ) :
    (splitScalarCenter hn a).val = GeneralLinear.scalar (n := n) a := rfl

variable (F) (D : Type u) [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

private def divisionScalarToCenter : Fˣ →* Subgroup.center Dˣ :=
  (Units.map (algebraMap F D).toMonoidHom).codRestrict _ fun a =>
    Subgroup.mem_center_iff.mpr fun x => Units.ext (Algebra.commutes a.val x.val).symm

omit [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace D] [IsModuleTopology F D] in
private theorem divisionScalarToCenter_bijective :
    Function.Bijective (divisionScalarToCenter F D) := by
  constructor
  · intro a b h
    exact Units.ext ((algebraMap F D).injective (congrArg (fun z : Subgroup.center Dˣ => z.val.val) h))
  · intro z
    have hz : z.val.val ∈ Subalgebra.center F D := by
      apply Subalgebra.mem_center_iff.mpr
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · exact congrArg Units.val (Subgroup.mem_center_iff.mp z.property (Units.mk0 x hx))
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hz)
    have ha₀ : a ≠ 0 := fun h => z.val.ne_zero (by simpa only [h, map_zero] using ha.symm)
    exact ⟨Units.mk0 a ha₀, Subtype.ext (Units.ext ha)⟩

/-- The center of the division unit group is the group of scalar units. -/
def divisionScalarCenter [IsTopologicalRing D] : Fˣ ≃ₜ* Subgroup.center Dˣ := by
  let e := MulEquiv.ofBijective (divisionScalarToCenter F D) (divisionScalarToCenter_bijective F D)
  let p := (Algebra.linearMap F D).leftInverse
  have hp (a : F) : p (algebraMap F D a) = a :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (algebraMap F D).injective) a
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map
      (algebraMap F D).toMonoidHom).subtype_mk _
  · have he (z : Subgroup.center Dˣ) : (e.symm z : F) = p z.val.val := by
      have h := congrArg (fun z : Subgroup.center Dˣ => z.val.val) (e.apply_symm_apply z)
      change algebraMap F D (e.symm z : F) = z.val.val at h
      rw [← h, hp]
    have hc : Continuous (fun z : Subgroup.center Dˣ => (e.symm z : F)) :=
      ((IsModuleTopology.continuous_of_linearMap p).comp
        (Units.continuous_val.comp continuous_subtype_val)).congr (fun z => (he z).symm)
    refine Units.continuous_iff.2 ⟨hc, ?_⟩
    exact (hc.comp continuous_inv).congr (fun z => congrArg Units.val (e.symm.map_inv z))

@[simp]
theorem divisionScalarCenter_val [IsTopologicalRing D] (a : Fˣ) :
    (divisionScalarCenter F D a).val = Units.map (algebraMap F D).toMonoidHom a := rfl

end Langlands.JacquetLanglands
