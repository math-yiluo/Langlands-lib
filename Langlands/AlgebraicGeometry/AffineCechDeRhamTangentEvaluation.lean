import Langlands.AlgebraicGeometry.AffineCechDeRhamDlogTangent
import Langlands.GroupScheme.GeneralLinearDualNumber

/-! # Natural evaluation of relative one-forms in a dual-number direction -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open Langlands.GroupScheme.GeneralLinear.DualNumber (coefficientMap coefficientMap_fst
  coefficientMap_snd)

variable {R A A' B B' : Type u} [CommRing R] [CommRing A] [CommRing A'] [CommRing B]
  [CommRing B'] [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
  (g : A →ₐ[R] DualNumber B)

/-- The augmentation of a point in the dual numbers of a base algebra. -/
abbrev epsilonAugmentation : A →ₐ[R] B := (TrivSqZeroExt.fstHom R B B).comp g

/-- The dual-number coefficient evaluates one-forms by a base-linear map. -/
def epsilonEvaluation : Ω[A⁄R] →ₗ[R] B := by
  let r := epsilonAugmentation g
  letI := r.toRingHom.toAlgebra
  let ev := epsilonCotangent r g (fun _ => rfl)
  exact
    { toFun := ev
      map_add' := ev.map_add
      map_smul' := fun c ω => by
        change ev (c • ω) = c • ev ω
        rw [← IsScalarTower.algebraMap_smul A c ω, map_smul]
        change r (algebraMap R A c) * _ = _
        rw [r.commutes, Algebra.smul_def] }

@[simp]
lemma epsilonEvaluation_D (x : A) :
    epsilonEvaluation g (KaehlerDifferential.D R A x) = (g x).snd :=
  epsilonCotangent_D _ g _ x

lemma epsilonEvaluation_smul (a : A) (ω : Ω[A⁄R]) :
    epsilonEvaluation g (a • ω) = (g a).fst * epsilonEvaluation g ω := by
  let r := epsilonAugmentation g
  let := r.toRingHom.toAlgebra
  exact (epsilonCotangent r g (fun _ => rfl)).map_smul a ω

lemma epsilonEvaluation_dlog_coefficients (v : Aˣ) :
    epsilonEvaluation g (dlog (R := R) v) =
      (g ((v⁻¹ : Aˣ) : A)).fst * (g (v : A)).snd := by
  rw [dlog, epsilonEvaluation_smul, epsilonEvaluation_D]

lemma epsilonEvaluation_dlog (v : Aˣ) (hv : (g (v : A)).fst = 1) :
    epsilonEvaluation g (dlog (R := R) v) = (g (v : A)).snd :=
  epsilonCotangent_dlog_of_augmentation_one _ g _ v hv

/-- A commutative square of dual-number points commutes with evaluation on
relative one-forms. -/
theorem epsilonEvaluation_natural (a : A →ₐ[R] A') (b : B →ₐ[R] B')
    (g' : A' →ₐ[R] DualNumber B')
    (h : ∀ x, coefficientMap b.toRingHom (g x) = g' (a x)) (ω : Ω[A⁄R]) :
    b (epsilonEvaluation g ω) = epsilonEvaluation g' (mapOne a ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction (p := fun ω _ =>
      b (epsilonEvaluation g ω) = epsilonEvaluation g' (mapOne a ω)) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩
    rw [epsilonEvaluation_D, mapOne_d, epsilonEvaluation_D]
    exact congrArg TrivSqZeroExt.snd (h x)
  · rw [(mapOne a).map_zero, (epsilonEvaluation g').map_zero,
      (epsilonEvaluation g).map_zero]
    exact map_zero b
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro x η _ hη
    have hx := congrArg TrivSqZeroExt.fst (h x)
    rw [coefficientMap_fst] at hx
    rw [epsilonEvaluation_smul, map_mul, map_smulₛₗ, epsilonEvaluation_smul]
    exact congrArg₂ (· * ·) hx hη

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
