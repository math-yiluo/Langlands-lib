import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-! # Finite spectral separation for quadratic families of central actions -/

noncomputable section

open Filter Set Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global

private theorem exists_det_polynomial_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D₀ D₁ : Module.End ℝ V) {c : ℝ} (hc : c ≠ 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ ∀ t : ℝ,
      p.eval t = LinearMap.det ((c * t ^ 2) • (1 : Module.End ℝ V) + t • D₁ + D₀) := by
  classical
  let b := Module.finBasis ℝ V
  let M₀ := LinearMap.toMatrix b b D₀
  let M₁ := LinearMap.toMatrix b b D₁
  let I : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ := 1
  let B t := (c * t ^ 2) • I + t • M₁ + M₀
  let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ[X] := fun i j =>
    (C c * X ^ 2) * C (I i j) + X * C (M₁ i j) + C (M₀ i j)
  let p := M.det
  have heval (t : ℝ) : p.eval t = (B t).det := by
    have hM : M.map (evalRingHom t) = B t := by
      ext i j
      change ((C c * X ^ 2) * C (I i j) + X * C (M₁ i j) + C (M₀ i j)).eval t = (B t) i j
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((evalRingHom t).map_det M).trans (congrArg Matrix.det hM)
  have hp : p ≠ 0 := by
    intro hzero
    let R (t : ℝ) := c • I + t • M₁ + t ^ 2 • M₀
    have hscaled (t : ℝ) (ht : t ≠ 0) : R t = t ^ 2 • B t⁻¹ := by
      ext i j
      simp only [R, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
    have hD : Continuous (fun t : ℝ => (R t).det) := by
      apply Continuous.matrix_det
      exact (continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_id.pow 2).smul continuous_const)
    have hFun : (fun t : ℝ => (R t).det) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hB : (B t⁻¹).det = 0 := by rw [← heval, hzero, Polynomial.eval_zero]
      rw [hscaled t ht, Matrix.det_smul, hB, mul_zero]
    have h₀ : (R 0).det = 0 := tendsto_nhds_unique
      (hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hFun.symm)
    have hR : (R 0).det = c ^ Module.finrank ℝ V := by
      simp [R, I]
    exact (pow_ne_zero _ hc) (hR.symm.trans h₀)
  refine ⟨p, hp, fun t => (heval t).trans ?_⟩
  rw [← LinearMap.det_toMatrix b, map_add, map_add, map_smul, map_smul, LinearMap.toMatrix_one]

section Intertwiner

variable {V T : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]

local notation "P" => V →ₗ[ℝ] T →ₗ[ℝ] ℂ

/-- Along a real parameter line a quadratic central action with nonzero scalar leading
coefficient cannot intertwine a fixed action on another finite-dimensional space except at
finitely many parameters. Continuity of a pairing at the line's origin extends the vanishing. -/
def QuadraticSpectralSeparationStatement : Prop :=
  have := ‹FiniteDimensional ℝ V›;
  have := ‹FiniteDimensional ℝ T›;
  ∀ (D₀ D₁ : Module.End ℝ V) (A : Module.End ℝ T) (c : ℝ), c ≠ 0 →
    ∀ L : ℝ → P,
      (∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ (v : V) (w : T),
        L t (((c * t ^ 2) • (1 : Module.End ℝ V) + t • D₁ + D₀) v) w = L t v (A w)) →
      ∀ (v : V) (w : T), ContinuousAt (fun t => L t v w) 0 → L 0 v w = 0

set_option maxHeartbeats 800000 in
theorem quadraticSpectralSeparation : QuadraticSpectralSeparationStatement (V := V) (T := T) := by
  intro D₀ D₁ A c hc L hEq v w hCont
  let pre (D : Module.End ℝ V) : Module.End ℝ P :=
    { toFun := fun f => f.comp D
      map_add' := fun f g => LinearMap.ext fun x => by rfl
      map_smul' := fun a f => LinearMap.ext fun x => by rfl }
  let aDual : Module.End ℝ (T →ₗ[ℝ] ℂ) :=
    { toFun := fun f => f.comp A
      map_add' := fun f g => LinearMap.ext fun x => by rfl
      map_smul' := fun a f => LinearMap.ext fun x => by rfl }
  let post : Module.End ℝ P :=
    { toFun := fun f => aDual.comp f
      map_add' := fun f g => LinearMap.ext fun x => map_add aDual (f x) (g x)
      map_smul' := fun a f => LinearMap.ext fun x => map_smul aDual a (f x) }
  let P₀ := pre D₀ - post
  let P₁ := pre D₁
  let Q (t : ℝ) := (c * t ^ 2) • (1 : Module.End ℝ P) + t • P₁ + P₀
  obtain ⟨p, hp, hDet⟩ := exists_det_polynomial_quadratic P₀ P₁ hc
  have hFin : {t : ℝ | p.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hp
  have hAvoid : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ¬ p.IsRoot t :=
    nhdsNE_le_cofinite 0 hFin.compl_mem_cofinite
  have hz : (fun t : ℝ => L t v w) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hAvoid, hEq] with t ht hRel
    have hQ : Q t (L t) = 0 := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change (c * t ^ 2) • L t x y + t • L t (D₁ x) y + (L t (D₀ x) y - L t x (A y)) = 0
      have h := sub_eq_zero.mpr (hRel x y)
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_add, map_smul, add_sub_assoc] using h
    have hne : (Q t).det ≠ 0 := by
      rw [← hDet t]
      exact ht
    have hu : IsUnit (Q t) := (LinearMap.isUnit_iff_isUnit_det (Q t)).mpr (isUnit_iff_ne_zero.mpr hne)
    have hzero : L t = 0 := ((Module.End.isUnit_iff _).mp hu).1 (hQ.trans (map_zero _).symm)
    rw [hzero]
    rfl
  exact tendsto_nhds_unique (hCont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hz.symm)

end Intertwiner

end Langlands.Global
