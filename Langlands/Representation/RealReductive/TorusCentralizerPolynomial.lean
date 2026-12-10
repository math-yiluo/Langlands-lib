import Langlands.Representation.RealReductive.AdjointNumeratorMatrix
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Polynomial elimination and continuation for a linear group -/

noncomputable section

set_option autoImplicit false

open scoped Matrix Topology
open Filter Module NormedSpace Set Langlands.LinearLieGroup

namespace Langlands.RealReductive.TorusCentralizer

universe u

section Elimination

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

/-- The equation for removing the negative-weight part by left multiplication has linear
part `y ↦ P (y x)` on the negative-weight space. -/
def eliminationMap {N : Submodule ℝ A} (P : A →ₗ[ℝ] N) (x : A) : Module.End ℝ N :=
  P.comp ((LinearMap.mulRight ℝ x).comp N.subtype)

/-- Cramer's rule gives a polynomial numerator for projecting `(1 + y) x` under `Q`,
where `y` solves `P (y x) = -P x`. -/
theorem exists_eliminationNumerator {N : Submodule ℝ A} (P : A →ₗ[ℝ] N) (Q : A →ₗ[ℝ] A) :
    ∃ (d : polynomialFunctions A) (numerator : A → A),
      (∀ l : Module.Dual ℝ A, (fun x => l (numerator x)) ∈ polynomialFunctions A) ∧
      (∀ (x : A) (y : N), eliminationMap P x y = -P x →
        numerator x = d.val x • Q ((1 + (y : A)) * x)) ∧
      (∀ x : A, Function.Bijective (eliminationMap P x) → d.val x ≠ 0) := by
  let b := Module.finBasis ℝ N
  let entry i j := (b.coord i).comp (P.comp (LinearMap.mulLeft ℝ (b j : A)))
  let M := Matrix.of fun i j => (⟨entry i j, dual_mem_polynomialFunctions (entry i j)⟩ :
    polynomialFunctions A)
  let rhs i := -((b.coord i).comp P)
  let v i : polynomialFunctions A := ⟨rhs i, dual_mem_polynomialFunctions (rhs i)⟩
  let w := M.adjugate *ᵥ v
  let d := M.det
  let numerator (x : A) := d.val x • Q x + ∑ i, (w i).val x • Q ((b i : A) * x)
  have hM (x : A) : (polynomialFunctionEval x).mapMatrix M =
      LinearMap.toMatrix b b (eliminationMap P x) := by
    ext i j
    rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    rfl
  have hd (x : A) : d.val x = (LinearMap.toMatrix b b (eliminationMap P x)).det := by
    change polynomialFunctionEval x M.det = _
    rw [RingHom.map_det, hM]
  refine ⟨d, numerator, ?_, ?_, ?_⟩
  · intro l
    have he : (fun x => l (numerator x)) =
        d.val * (l.comp Q : A → ℝ) + ∑ i,
          (w i).val * (l.comp (Q.comp (LinearMap.mulLeft ℝ (b i : A))) : A → ℝ) := by
      funext x
      simp only [numerator, map_add, map_sum, map_smul, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Finset.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ d.property (dual_mem_polynomialFunctions _))
      (Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.mul_mem _ (w i).property (dual_mem_polynomialFunctions _))
  · intro x y hy
    have hv (i : Fin (finrank ℝ N)) : (polynomialFunctionEval x) (v i) =
        b.repr (eliminationMap P x y) i := by
      rw [hy, ← Module.Basis.coord_apply]
      change -(b.coord i (P x)) = b.coord i (-P x)
      rw [map_neg]
    have hw (i : Fin (finrank ℝ N)) : (w i).val x = d.val x * b.repr y i := by
      let φ := polynomialFunctionEval x
      have he : φ ∘ v = b.repr (eliminationMap P x y) := funext hv
      change φ ((M.adjugate *ᵥ v) i) = _
      rw [RingHom.map_mulVec]
      change ((φ.mapMatrix M.adjugate) *ᵥ (φ ∘ v)) i = _
      rw [φ.map_adjugate, hM x, he,
        ← LinearMap.toMatrix_mulVec_repr b b, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hd]
    have hy' : (y : A) = ∑ i, b.repr y i • (b i : A) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using (congrArg N.subtype (b.sum_repr y)).symm
    change d.val x • Q x + ∑ i, (w i).val x • Q ((b i : A) * x) = _
    simp_rw [hw, ← smul_smul]
    rw [← Finset.smul_sum, ← smul_add, add_mul, one_mul, map_add]
    congr 2
    conv_rhs => rw [hy']
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  · intro x hx
    rw [hd]
    exact ((LinearEquiv.ofBijective (eliminationMap P x) hx).isUnit_det b b).ne_zero

omit [FiniteDimensional ℝ A] in
/-- For an ambient polynomial `p`, substituting `numerator / d` and clearing powers of the
common denominator yields another ambient polynomial. -/
theorem exists_polynomial_substitution (d : polynomialFunctions A) (numerator : A → A)
    (hn : ∀ l : Module.Dual ℝ A, (fun x => l (numerator x)) ∈ polynomialFunctions A)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) :
    ∃ n : ℕ, ∃ q : polynomialFunctions A, ∀ x z, numerator x = d.val x • z →
      q.val x = d.val x ^ n * p z := by
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    refine ⟨1, ⟨_, hn l⟩, fun x z h => ?_⟩
    change l (numerator x) = d.val x ^ 1 * l z
    rw [h, map_smul, pow_one, smul_eq_mul]
  | algebraMap c =>
    exact ⟨0, algebraMap ℝ (polynomialFunctions A) c, fun _ _ _ => by simp⟩
  | add p r _ _ hp hr =>
    obtain ⟨m, q, hq⟩ := hp
    obtain ⟨n, s, hs⟩ := hr
    refine ⟨m + n, d ^ n * q + d ^ m * s, fun x z h => ?_⟩
    change d.val x ^ n * q.val x + d.val x ^ m * s.val x = d.val x ^ (m + n) * (p z + r z)
    rw [hq x z h, hs x z h, pow_add]
    ring
  | mul p r _ _ hp hr =>
    obtain ⟨m, q, hq⟩ := hp
    obtain ⟨n, s, hs⟩ := hr
    refine ⟨m + n, q * s, fun x z h => ?_⟩
    change q.val x * s.val x = d.val x ^ (m + n) * (p z * r z)
    rw [hq x z h, hs x z h, pow_add]
    ring

end Elimination

section Continuation

open private exists_analytic_curve from Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

/-- A polynomial function vanishing on a neighborhood of the identity in a linear Lie group
vanishes on its identity component. -/
theorem polynomial_zero_on_identityComponent {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (hH : IsExpLieAlgebra H L) {p : A → ℝ} (hp : p ∈ polynomialFunctions A)
    (hnear : ∀ᶠ u : H in 𝓝 (1 : H), p (u : Aˣ) = 0) :
    ∀ u ∈ connectedComponent (1 : H), p (u : Aˣ) = 0 := by
  intro u hu
  obtain ⟨c, hc, hc0, hc1, hca⟩ := exists_analytic_curve hH u hu
  have ha : AnalyticOnNhd ℝ (fun t => p (c t : Aˣ)) univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions (fun t _ => hca t) hp
  have hnear' : ∀ᶠ y : H in 𝓝 (c 0), p (y : Aˣ) = 0 := hc0.symm ▸ hnear
  have hzero : (fun t => p (c t : Aˣ)) =ᶠ[𝓝 0] (fun _ => 0) :=
    hc.continuousAt.eventually hnear'
  have h := ha.eq_of_eventuallyEq analyticOnNhd_const hzero
  simpa only [hc1] using congrFun h 1

end Continuation

end Langlands.RealReductive.TorusCentralizer
