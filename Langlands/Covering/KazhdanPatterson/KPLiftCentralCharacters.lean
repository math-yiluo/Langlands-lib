import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter
import Langlands.JacquetLanglands.ScalarCenters
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Langlands.Representation.Classification.ProductLeviCentralCharacter

/-! # Central characters in the unitary metaplectic lift -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (splitScalarCenter)
open Filter
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v w

variable {F : Type u} [Field F] {r n : ℕ}
  {A : Type v} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (hA : ∀ a : A, a ^ n = 1) {ω : Fˣ →* ℂˣ} {ωt : Subgroup.center σ.Extension →* ℂˣ}
  (hcomp : ∀ a : Fˣ, ωt ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩ = ω a)

include hcomp in
/-- Compatibility forces the linear character to kill the roots of unity of order dividing `n`. -/
theorem eq_one_of_scalarPowerLift_compatibility (a : Fˣ) (ha : a ^ n = 1) : ω a = 1 := by
  have he : scalarPowerLift σ n a = scalarPowerLift σ n 1 := by
    rw [scalarPowerLift, scalarPowerLift, ha, one_pow]
  rw [← hcomp, ← map_one ω, ← hcomp]
  exact congrArg ωt (Subtype.ext he)

include hcomp in
/-- Raising twice removes the discrepancy between the power of a lift and the section
at the power. -/
theorem pow_pow_of_scalarPowerLift_compatibility (z : Subgroup.center σ.Extension)
    {a : Fˣ} (hz : projection σ z.val = scalar a) : (ωt z ^ n) ^ n = ω a ^ n := by
  rw [← hcomp, ← map_pow, ← map_pow, ← map_pow]
  apply congrArg ωt
  apply Subtype.ext
  apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n hA)
  change projection σ (z.val ^ n) = projection σ (scalarPowerLift σ n a)
  rw [map_pow, hz, projection_scalarPowerLift, map_pow]

include hcomp in
/-- Unitarity on the small centre implies unitarity on the entire centre. -/
theorem norm_eq_one_of_scalarPowerLift_compatibility (hn : n ≠ 0)
    (hω : ∀ a, ‖(ω a : ℂ)‖ = 1) (z : Subgroup.center σ.Extension) : ‖(ωt z : ℂ)‖ = 1 := by
  have hz := σ.right_mem_center z.property
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  have he := pow_pow_of_scalarPowerLift_compatibility σ hA hcomp z (a := a) ha.symm
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp
  apply (pow_eq_one_iff_of_nonneg (pow_nonneg (norm_nonneg _) n) hn).mp
  rw [← norm_pow, ← norm_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    he, Units.val_pow_eq_pow_val, norm_pow, hω, one_pow]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The scalar of the projection of a central element, in positive rank. -/
noncomputable def kpCenterScalarProjection (hr : 0 < r) : Subgroup.center σ.Extension →* Fˣ :=
  (splitScalarCenter (F := F) hr).symm.toMonoidHom.comp
    (((projection σ).comp (Subgroup.center σ.Extension).subtype).codRestrict
      (Subgroup.center (GeneralLinear r F)) fun z => σ.right_mem_center z.property)

@[simp]
theorem scalar_kpCenterScalarProjection (hr : 0 < r) (z : Subgroup.center σ.Extension) :
    scalar (kpCenterScalarProjection σ hr z) = projection σ z.val :=
  congrArg Subtype.val ((splitScalarCenter (F := F) hr).apply_symm_apply
    ⟨projection σ z.val, σ.right_mem_center z.property⟩)

theorem continuous_kpCenterScalarProjection (D : LocalSplitData (projection σ)) (hr : 0 < r) :
    letI := D.topology
    Continuous (kpCenterScalarProjection σ hr) := by
  let := D.topology
  exact (splitScalarCenter (F := F) hr).symm.continuous.comp
    ((D.continuous_projection.comp continuous_subtype_val).subtype_mk
      (fun z : Subgroup.center σ.Extension => σ.right_mem_center z.property))

include hcomp in
/-- Smoothness likewise passes to the prescribed cover character for any local splitting. -/
theorem isOpen_ker_of_scalarPowerLift_compatibility (D : LocalSplitData (projection σ))
    (hr : 0 < r) (hn : (n : F) ≠ 0) (hω : IsOpen (ω.ker : Set Fˣ)) :
    letI := D.topology
    IsOpen (ωt.ker : Set (Subgroup.center σ.Extension)) := by
  let := D.topology
  let := D.isTopologicalGroup
  let p := kpCenterScalarProjection σ hr
  have hp : Continuous p := continuous_kpCenterScalarProjection σ D hr
  have hp1 : p 1 = 1 := map_one _
  have hsmall : ∀ᶠ b : Fˣ in 𝓝 1, ∃ a : Fˣ, ω a = 1 ∧ scalar (n := r) a ∈ D.base ∧
      (a ^ n) ^ n = b := by
    rw [← localFieldPowerMapOpenAtOne_units (F := F) (n * n) (by rw [Nat.cast_mul]; exact mul_ne_zero hn hn)]
    change ∀ᶠ a : Fˣ in 𝓝 1, ∃ b : Fˣ, ω b = 1 ∧ scalar (n := r) b ∈ D.base ∧
      (b ^ n) ^ n = a ^ (n * n)
    have hb := D.base.isOpen.preimage GeneralLinear.scalarContinuous.continuous
    filter_upwards [hω.mem_nhds ω.ker.one_mem, hb.mem_nhds
      (show scalar (n := r) (1 : Fˣ) ∈ D.base by rw [map_one]; exact D.base.one_mem)] with a ha hu
    exact ⟨a, ha, hu, (pow_mul a n n).symm⟩
  apply ωt.ker.isOpen_of_mem_nhds (g := 1)
  have hlim : Tendsto p (𝓝 1) (𝓝 1) := hp1 ▸ hp.continuousAt (x := 1)
  have hsub := D.isClopen_range_lift.2.preimage
    (continuous_subtype_val (p := fun x => x ∈ Subgroup.center σ.Extension))
  filter_upwards [hlim.eventually hsmall, hsub.mem_nhds
    (show (1 : σ.Extension) ∈ Set.range D.lift from ⟨1, map_one _⟩)] with z hz hu
  obtain ⟨a, ha, hb, he⟩ := hz
  obtain ⟨u, hu⟩ := hu
  let v : D.base := ⟨scalar a, hb⟩
  have hz' : scalar (p z) = projection σ z.val := scalar_kpCenterScalarProjection σ hr z
  have huv : u = (v ^ n) ^ n := by
    apply Subtype.ext
    rw [← D.projects, hu, ← hz', ← he, map_pow, map_pow]
    rfl
  let t : Subgroup.center σ.Extension := ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
  have hzt : z = t ^ n := by
    apply Subtype.ext
    rw [← hu, huv, map_pow, map_pow]
    apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n hA)
    rw [map_pow, D.projects]
    change scalar a ^ n = projection σ (scalarPowerLift σ n a)
    rw [projection_scalarPowerLift, map_pow]
  change ωt z = 1
  rw [hzt, map_pow, show ωt t = ω a from hcomp a, ha, one_pow]

/-- The linear hypotheses in the unitary lifting problem give square-integrability
without a twist, and an open kernel for the specified scalar character. -/
theorem squareIntegrable_of_unitary_scalarCharacter (hr : 0 < r)
    {W : Type w} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear r F) W}
    (hi : π.IsIrreducible) (hs : JacquetLanglands.IsEssentiallySquareIntegrable π)
    (hc : Classification.HasScalarCharacter π scalar ω) (hω : ∀ a, ‖(ω a : ℂ)‖ = 1) :
    JacquetLanglands.IsSquareIntegrable π ∧ IsOpen (ω.ker : Set Fˣ) := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hi
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) π.asModule
  have ho := hc.isOpen_ker GeneralLinear.scalarContinuous.continuous hs.isAdmissible.1
  let e := splitScalarCenter (F := F) hr
  refine ⟨hs.isSquareIntegrable_of_unitaryCentralCharacter hr
    ⟨ω.comp e.symm.toMonoidHom, ho.preimage e.symm.continuous, fun z => hω (e.symm z), ?_⟩, ho⟩
  intro z v
  obtain ⟨a, rfl⟩ := e.surjective z
  change π (scalar a) v = (ω (e.symm (e a)) : ℂ) • v
  rw [e.symm_apply_apply, hc]

end Langlands.KazhdanPatterson
