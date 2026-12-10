import Langlands.Representation.RealReductive.Representation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Unitary models of finite-dimensional representations of compact groups

A finite-dimensional complex representation of a compact group whose matrix coefficients
`m ↦ ℓ (A m v)` are continuous is equivalent to a continuous unitary representation on a Euclidean
space. The invariant inner product is the average `⟨x, y⟩ = ∫_M ⟨A(m⁻¹) x, A(m⁻¹) y⟩₀ dm` of a
coordinate inner product over the normalized Haar measure, and an orthonormal basis for it
identifies the space with a Euclidean space.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory ComplexConjugate

namespace Langlands.RealReductive

universe uM uV w'

/-- A finite-dimensional complex representation of a compact group with continuous matrix
coefficients is equivalent to a continuous unitary representation on a finite-dimensional Hilbert
space. -/
theorem exists_unitary_hilbertRepresentation_of_compact {M : Type uM} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : M →* (V →ₗ[ℂ] V)) (hA : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun m => ℓ (A m v)) :
    ∃ (σ : HilbertRepresentation.{uM, w'} M) (e : V ≃ₗ[ℂ] σ.Space),
      FiniteDimensional ℂ σ.Space ∧ σ.IsUnitary ∧ ∀ (m : M) (v : V), σ.action m (e v) = e (A m v) := by
  classical
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let μ : Measure M := Measure.haarMeasure ⊤
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  -- a coordinate inner product
  let n := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let f : V →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearMap ∘ₗ b.equivFun.toLinearMap
  have hf : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    have h1 : b.equivFun x = 0 := (EuclideanSpace.equiv (Fin n) ℂ).symm.injective (by
      rw [map_zero]; exact hx)
    exact b.equivFun.injective (by rw [h1, map_zero])
  have hcont : ∀ v : V, Continuous fun m => f (A m v) := by
    intro v
    exact (EuclideanSpace.equiv (Fin n) ℂ).symm.continuous.comp
      (continuous_pi fun i => hA v ((LinearMap.proj i).comp b.equivFun.toLinearMap))
  -- the averaged form
  let g : V → V → M → ℂ := fun x y m => inner ℂ (f (A m⁻¹ x)) (f (A m⁻¹ y))
  have hgc : ∀ x y, Continuous (g x y) := fun x y =>
    ((hcont x).comp continuous_inv).inner ((hcont y).comp continuous_inv)
  have hgi : ∀ x y, Integrable (g x y) μ := fun x y =>
    (hgc x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinv : ∀ (m₀ : M) (x y : V),
      (∫ m, g (A m₀ x) (A m₀ y) m ∂μ) = ∫ m, g x y m ∂μ := by
    intro m₀ x y
    rw [← integral_mul_left_eq_self (g x y) m₀⁻¹]
    congr 1
    ext m
    simp only [g, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  let core : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => ∫ m, g x y m ∂μ
      conj_inner_symm := fun x y => by
        show conj (∫ m, g y x m ∂μ) = ∫ m, g x y m ∂μ
        rw [← integral_conj]
        congr 1
        ext m
        exact inner_conj_symm _ _
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (∫ m, g x x m ∂μ)
        rw [← integral_re (hgi x x)]
        exact integral_nonneg fun m => inner_self_nonneg
      add_left := fun x y z => by
        show ∫ m, g (x + y) z m ∂μ = ∫ m, g x z m ∂μ + ∫ m, g y z m ∂μ
        rw [← integral_add (hgi x z) (hgi y z)]
        congr 1
        ext m
        simp only [g, map_add, inner_add_left]
      smul_left := fun x y r => by
        show ∫ m, g (r • x) y m ∂μ = conj r * ∫ m, g x y m ∂μ
        rw [← integral_const_mul]
        congr 1
        ext m
        simp only [g, map_smul, inner_smul_left]
      definite := fun x hx => by
        have hx' : ∫ m, g x x m ∂μ = 0 := hx
        let h : M → ℝ := fun m => ‖f (A m⁻¹ x)‖ ^ 2
        have hgh : ∀ m, g x x m = (h m : ℂ) := fun m => by
          simp only [g, h, inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
        have hhc : Continuous h := (((hcont x).comp continuous_inv).norm).pow 2
        have hint : ∫ m, h m ∂μ = 0 := by
          have h2 : (∫ m, (h m : ℂ) ∂μ) = 0 := by
            rw [← hx']
            congr 1
            ext m
            exact (hgh m).symm
          rw [integral_complex_ofReal] at h2
          exact_mod_cast h2
        have hae := (integral_eq_zero_iff_of_nonneg (fun m => by positivity)
          (hhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
        have hzero : h = 0 := (hhc.ae_eq_iff_eq μ continuous_const).mp hae
        have h1 : h 1 = 0 := congrFun hzero 1
        simp only [h, inv_one, map_one, Module.End.one_apply] at h1
        exact hf x (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)) }
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ core
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y : V, inner ℂ x y = ∫ m, g x y m ∂μ := fun x y => rfl
  -- an orthonormal basis for the averaged form
  let k := Module.finrank ℂ V
  let E := EuclideanSpace ℂ (ULift.{w'} (Fin k))
  let e : V ≃ₗᵢ[ℂ] E := (stdOrthonormalBasis ℂ V).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ Equiv.ulift.symm)
  let act : M →* (E →L[ℂ] E) :=
    { toFun := fun m => LinearMap.toContinuousLinearMap
        ((e.toLinearEquiv : V →ₗ[ℂ] E) ∘ₗ A m ∘ₗ (e.symm.toLinearEquiv : E →ₗ[ℂ] V))
      map_one' := by
        ext1 x
        simp
      map_mul' := by
        intro a c
        ext1 x
        simp [map_mul] }
  have hact_apply : ∀ (m : M) (x : E), act m x = e (A m (e.symm x)) := fun m x => rfl
  have hactc : Continuous fun m => act m := by
    rw [continuous_clm_apply]
    intro y
    have h1 : Continuous fun m => (EuclideanSpace.equiv (ULift.{w'} (Fin k)) ℂ)
        (e (A m (e.symm y))) :=
      continuous_pi fun i => hA (e.symm y) ((LinearMap.proj i).comp
        ((EuclideanSpace.equiv (ULift.{w'} (Fin k)) ℂ).toLinearMap.comp
          e.toLinearEquiv.toLinearMap))
    exact ((EuclideanSpace.equiv (ULift.{w'} (Fin k)) ℂ).symm.continuous.comp h1).congr
      (fun m => by simp [hact_apply])
  let σ : HilbertRepresentation.{uM, w'} M :=
    { Space := E
      action := act
      continuous_action := (hactc.comp continuous_fst).clm_apply continuous_snd }
  refine ⟨σ, e.toLinearEquiv, inferInstanceAs (FiniteDimensional ℂ E), ?_, ?_⟩
  · intro m x y
    show inner ℂ (act m x) (act m y) = inner ℂ x y
    rw [hact_apply, hact_apply, LinearIsometryEquiv.inner_map_map, hinner, hinv,
      ← hinner, ← LinearIsometryEquiv.inner_map_map e, e.apply_symm_apply, e.apply_symm_apply]
  · intro m v
    show act m (e v) = e (A m v)
    rw [hact_apply, e.symm_apply_apply]

end Langlands.RealReductive
