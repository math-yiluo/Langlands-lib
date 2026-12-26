import Langlands.Stabilization.Local.ArchimedeanRetraction
import Langlands.Stabilization.Local.RealInversionProof

/-! # Recovering the radius and angle from idèle classes -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanRetraction

open Langlands.Global Langlands.Global.AdelicFunctoriality RealInversion
open Langlands.Global.IdeleAbsoluteValue NumberField.InfinitePlace.Completion
open scoped NNReal ComplexConjugate

universe u

/-- The principal idèles are closed, as the preimage of the closed principal
adèles; this makes the idèle class group Hausdorff. -/
private theorem closed_principal (E : Type u) [Field E] [NumberField E] :
    IsClosed (principalIdeles E : Set (Ideles E)) := by
  have h : (principalIdeles E : Set (Ideles E)) =
      Units.val ⁻¹' (principalAdeles E : Set (Adeles E)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, hy⟩
      change diagonal E y = x.val at hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        have : Nontrivial (Adeles E) :=
          (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers E) E).nontrivial
        exact x.ne_zero (hy.symm.trans (map_zero _))
      exact ⟨Units.mk0 y hy0, Units.ext hy⟩
  rw [h]
  exact (principalAdeles_isClosed E).preimage Units.continuous_val

private def radius : ℂˣ →ₜ* ℝ≥0ˣ where
  toMonoidHom := Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom
  continuous_toFun := Continuous.units_map _ continuous_nnnorm

private theorem radius_pos (r : ℝ≥0ˣ) : radius (positiveUnit r) = r := by
  apply Units.ext
  apply NNReal.eq
  change ‖((r.val : ℝ) : ℂ)‖ = (r.val : ℝ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.val.coe_nonneg]

private def phase : ℂˣ →ₜ* ℂˣ :=
  (ContinuousMonoidHom.id _) * (positiveUnit.comp radius)⁻¹

private theorem phase_apply (z : ℂˣ) : phase z = z * (positiveUnit (radius z))⁻¹ := rfl

private theorem radius_phase (z : ℂˣ) : radius (phase z) = 1 := by
  rw [phase_apply, map_mul, map_inv, radius_pos, mul_inv_cancel]

private theorem norm_phase (z : ℂˣ) : ‖(phase z).val‖ = 1 :=
  congrArg (fun a : ℝ≥0ˣ => (a.val : ℝ)) (radius_phase z)

private theorem phase_self (z : ℂˣ) : phase (phase z) = phase z := by
  rw [phase_apply (phase z), radius_phase, map_one, inv_one, mul_one]

private theorem conjugate_phase (z : ℂˣ) : conjugate (phase z) = (phase z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  change (phase z).val * conj (phase z).val = (1 : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, Complex.ofReal_one]

private theorem phase_conjugate (z : ℂˣ) : phase (conjugate z) = (phase z)⁻¹ := by
  have hr : radius (conjugate z) = radius z := by
    apply Units.ext
    apply NNReal.eq
    exact Complex.norm_conj _
  have hp : conjugate (positiveUnit (radius z)) = positiveUnit (radius z) :=
    Units.ext (Complex.conj_ofReal _)
  rw [← conjugate_phase, phase_apply, phase_apply, hr, map_mul, map_inv, hp]

variable {E : Type u} [Field E] [NumberField E] {w : InfinitePlace E} (h : w.IsComplex)

private theorem absolute_complex (z : ℂˣ) :
    ideleClass E (atComplex h z) = (radius z) ^ 2 := by
  apply Units.ext
  apply NNReal.eq
  let y := complexUnit h z
  have hn := (isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero (extensionEmbedding w)) y.val
  rw [embedding_complexUnit] at hn
  change ((ideleClass E (infiniteClassInclusion E w y) : ℝ≥0) : ℝ) = _
  rw [coe_ideleClass_infiniteClassInclusion, h.mult_eq_two, ← hn,
    Units.val_pow_eq_pow_val, NNReal.coe_pow]
  rfl

private def lengthHom (E : Type u) [Field E] [NumberField E] : IdeleClasses E →ₜ* ℂˣ :=
  positiveUnit.comp (positiveSqrt.comp (ideleClass E))

private theorem length_complex (z : ℂˣ) :
    lengthHom E (atComplex h z) = positiveUnit (radius z) := by
  change positiveUnit (positiveSqrt (ideleClass E (atComplex h z))) = _
  rw [absolute_complex]
  apply congrArg positiveUnit
  apply Units.ext
  change NNReal.sqrt ((radius z ^ 2).val) = _
  rw [Units.val_pow_eq_pow_val, NNReal.sqrt_sq]

private theorem radius_length (x : IdeleClasses E) : radius (lengthHom E x) ^ 2 = ideleClass E x := by
  change radius (positiveUnit (positiveSqrt (ideleClass E x))) ^ 2 = _
  rw [radius_pos, positiveSqrt_sq]

private theorem assemble (f : IdeleClasses E →ₜ* ℂˣ)
    (hf : ∀ z, f (atComplex h z) = phase z) :
    Retracts h ((phase.comp f) * lengthHom E) := by
  constructor
  · intro z
    change phase (f (atComplex h z)) * lengthHom E (atComplex h z) = z
    rw [hf, phase_self, length_complex, phase_apply, inv_mul_cancel_right]
  · intro x
    have he : radius (phase (f x) * lengthHom E x) ^ 2 = ideleClass E x := by
      rw [map_mul, radius_phase, one_mul, radius_length]
    have hh := congrArg (fun a : ℝ≥0ˣ => (a.val : ℝ)) he
    rw [Units.val_pow_eq_pow_val, NNReal.coe_pow] at hh
    exact hh

private def circleUnit : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun := Continuous.of_coeHom_comp continuous_subtype_val

include h in
private theorem extend_phase : ∃ f : IdeleClasses E →ₜ* ℂˣ, ∀ z, f (atComplex h z) = phase z := by
  let K := (ideleClass E).toMonoidHom.ker
  have : IsClosed (principalIdeles E : Set (Ideles E)) := closed_principal E
  have : CompactSpace K := isCompact_iff_compactSpace.mp (NormOneIdeleClass.isCompact_ker_ideleClass E)
  let j := atComplex h
  have hi (u : Circle) : j (circleUnit u) ∈ K := by
    have hu : radius (circleUnit u) = 1 := Units.ext u.nnnorm_coe
    change ideleClass E (atComplex h (circleUnit u)) = 1
    rw [absolute_complex, hu, one_pow]
  let i : Circle →ₜ* K :=
    { toFun := fun u => ⟨j (circleUnit u), hi u⟩
      map_one' := Subtype.ext (map_one (j.comp circleUnit))
      map_mul' u v := Subtype.ext (map_mul (j.comp circleUnit) u v)
      continuous_toFun := (j.continuous.comp circleUnit.continuous).subtype_mk hi }
  have hk (u : Circle) (hu : i u = 1) : circleUnit u = 1 := by
    apply atComplex_injective h
    rw [map_one]
    exact congrArg Subtype.val hu
  have he : CompactExtension.Statement.{u,0} := CompactExtension.extend
  unfold CompactExtension.Statement at he
  obtain ⟨φ, hφ⟩ := (he (G := K) (H := Circle) i circleUnit).mpr hk
  let g : IdeleClasses E →ₜ* IdeleClasses E :=
    { toFun := fun x => x * j (lengthHom E x)⁻¹
      map_one' := by simp
      map_mul' a b := by
        rw [map_mul, mul_inv, map_mul]
        exact mul_mul_mul_comm a b (j (lengthHom E a)⁻¹) (j (lengthHom E b)⁻¹)
      continuous_toFun := continuous_id.mul (j.continuous.comp (lengthHom E).continuous.inv) }
  have hg (x : IdeleClasses E) : g x ∈ K := by
    change ideleClass E (x * atComplex h (lengthHom E x)⁻¹) = 1
    rw [map_inv (atComplex h), map_mul, map_inv, absolute_complex, radius_length, mul_inv_cancel]
  let p : IdeleClasses E →ₜ* K :=
    { toFun := fun x => ⟨g x, hg x⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' a b := Subtype.ext (map_mul g a b)
      continuous_toFun := g.continuous.subtype_mk hg }
  refine ⟨φ.comp p, fun z => ?_⟩
  let u : Circle := ⟨(phase z).val, mem_sphere_zero_iff_norm.mpr (norm_phase z)⟩
  have hu : circleUnit u = phase z := Units.ext rfl
  have hp : p (atComplex h z) = i u := by
    apply Subtype.ext
    change atComplex h z * atComplex h (lengthHom E (atComplex h z))⁻¹ = atComplex h (circleUnit u)
    rw [hu, phase_apply, map_mul, length_complex]
  change φ (p (atComplex h z)) = _
  rw [hp]
  exact (DFunLike.congr_fun hφ u).trans hu

/-- Retraction at arbitrary complex places, equivariant at a ramified place
of a quadratic extension. -/
theorem retract : Statement.{u} := by
  constructor
  · intro E _ _ w hw
    obtain ⟨f, hf⟩ := extend_phase hw
    exact ⟨_, assemble hw f hf⟩
  · intro F E _ _ _ _ _ _ w hw σ hσ
    obtain ⟨f, hf, hσf⟩ := (RealInversion.globalize w hw σ hσ).2.2.2 phase phase_conjugate
    refine ⟨_, assemble hw.isComplex f (fun z => DFunLike.congr_fun hf z), fun x => ?_⟩
    have hν : ideleClass E (ideleClassEquiv σ.toRingEquiv x) = ideleClass E x := by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact full_ideleEquiv_algEquiv σ a
    have hl : lengthHom E (ideleClassEquiv σ.toRingEquiv x) = lengthHom E x :=
      congrArg (fun r => positiveUnit (positiveSqrt r)) hν
    have hc : conjugate (lengthHom E x) = lengthHom E x := Units.ext (Complex.conj_ofReal _)
    change phase (f (ideleClassEquiv σ.toRingEquiv x)) * lengthHom E (ideleClassEquiv σ.toRingEquiv x) =
      conjugate (phase (f x) * lengthHom E x)
    rw [hσf, map_inv, hl, map_mul, conjugate_phase, hc]

end Langlands.Stabilization.Local.ArchimedeanRetraction
