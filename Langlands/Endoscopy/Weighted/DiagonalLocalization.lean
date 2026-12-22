import Langlands.GroupScheme.SpecialLinearInnerForm.GaloisDescent
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Galois descent of a principal open at a fixed element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.CentralSimple

universe u v
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A : Type v} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
  (ρ : SemilinearGaloisAction k K A) (t : ρ.fixed)

/-- Extend semilinear transport to fractions with denominators powers of a fixed element. -/
def awayTransport (σ : Gal(K/k)) : Localization.Away t.val →+* Localization.Away t.val :=
  IsLocalization.Away.lift t.val
    (g := (algebraMap A (Localization.Away t.val)).comp (ρ.act σ)) (by
      rw [RingHom.comp_apply, ρ.act_fixed]
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp] theorem awayTransport_apply (σ : Gal(K/k)) (a : A) :
    awayTransport ρ t σ (algebraMap A _ a) = algebraMap A _ (ρ.act σ a) :=
  IsLocalization.Away.lift_eq _ _ _

/-- Galois action on the principal localization. -/
def awayDescent : SemilinearGaloisAction k K (Localization.Away t.val) where
  act := awayTransport ρ t
  act_algebraMap σ c := by
    rw [IsScalarTower.algebraMap_apply K A, awayTransport_apply, ρ.act_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  act_one x := by
    have h : awayTransport ρ t 1 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers t.val)
      exact RingHom.ext fun a => by simp [ρ.act_one]
    exact DFunLike.congr_fun h x
  act_mul σ τ x := by
    have h : awayTransport ρ t (σ * τ) =
        (awayTransport ρ t σ).comp (awayTransport ρ t τ) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers t.val)
      exact RingHom.ext fun a => by simp [ρ.act_mul]
    exact DFunLike.congr_fun h x

@[simp] theorem awayDescent_act (σ : Gal(K/k)) (a : A) :
    (awayDescent ρ t).act σ (algebraMap A _ a) = algebraMap A _ (ρ.act σ a) :=
  awayTransport_apply ρ t σ a

/-- The canonical restriction on the two fixed rings. -/
def awayFixedMap : ρ.fixed →ₐ[k] (awayDescent ρ t).fixed where
  toFun a := ⟨algebraMap A _ a.val, fun σ => by rw [awayDescent_act, ρ.act_fixed]⟩
  map_one' := Subtype.ext (map_one (algebraMap A _))
  map_mul' a b := Subtype.ext (map_mul (algebraMap A _) a.val b.val)
  map_zero' := Subtype.ext (map_zero (algebraMap A _))
  map_add' a b := Subtype.ext (map_add (algebraMap A _) a.val b.val)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply k A _ c).symm

@[simp] theorem awayFixedMap_val (a : ρ.fixed) :
    (awayFixedMap ρ t a).val = algebraMap A _ a.val := rfl

variable [FiniteDimensional k K]

theorem awayFixedMap_trace (a : A) :
    awayFixedMap ρ t (ρ.trace a) = (awayDescent ρ t).trace (algebraMap A _ a) := by
  apply Subtype.ext
  simp only [awayFixedMap_val, SemilinearGaloisAction.coe_trace, map_sum, awayDescent_act]

/-- The invariant ring of the principal open is the corresponding principal localization
of the invariant ring, without a condition on the order of the Galois group. -/
theorem awayFixedMap_localization [IsGalois k K] :
    letI := (awayFixedMap ρ t).toRingHom.toAlgebra
    IsLocalization.Away t (awayDescent ρ t).fixed := by
  let _ := (awayFixedMap ρ t).toRingHom.toAlgebra
  apply IsLocalization.Away.mk
  · have hu : IsUnit (algebraMap A (Localization.Away t.val) t.val) :=
      IsLocalization.Away.algebraMap_isUnit _
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hw' (σ) : (awayDescent ρ t).act σ w = w := by
      apply hu.mul_left_cancel
      have h := congrArg ((awayDescent ρ t).act σ) hw
      rwa [map_mul, awayDescent_act, ρ.act_fixed, map_one, ← hw] at h
    exact IsUnit.of_mul_eq_one (M := (awayDescent ρ t).fixed) ⟨w, hw'⟩ (Subtype.ext hw)
  · intro y
    obtain ⟨c, hc⟩ := Algebra.trace_surjective k K 1
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj t.val y.val
    let b : (awayDescent ρ t).fixed := y * (awayFixedMap ρ t t) ^ m
    have hb : b.val = algebraMap A _ a := ha
    refine ⟨m, ρ.trace (algebraMap K A c * a), ?_⟩
    change b = awayFixedMap ρ t _
    rw [awayFixedMap_trace, map_mul, ← hb, ← IsScalarTower.algebraMap_apply,
      SemilinearGaloisAction.trace_algebraMap_mul, hc, one_smul]
  · intro a b h
    have h' : algebraMap A (Localization.Away t.val) a.val = algebraMap A _ b.val :=
      congrArg Subtype.val h
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq t.val h'
    exact ⟨m, Subtype.ext hm⟩

end Langlands.Endoscopy.Weighted
