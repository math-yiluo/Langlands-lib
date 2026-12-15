import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false

namespace Langlands.RealReductive

theorem polynomialCoordinates (E F G H : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup H] [Module ℝ H] : PolynomialCoordinatesStatement E F G H := by
  intro B p q hp hq l
  let b := Module.finBasis ℝ F
  have e : (fun x => l (B (p x) (q x))) =
      ∑ i, (fun x => b.coord i (p x)) * (fun x => l (B (b i) (q x))) := by
    funext x
    have h : B (p x) (q x) = ∑ i, b.coord i (p x) • B (b i) (q x) := calc
      _ = B (∑ i, b.coord i (p x) • b i) (q x) := by rw [show (∑ i, b.coord i (p x) • b i) =
          p x from b.sum_repr _]
      _ = _ := by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [h, map_sum]
    simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul]
  rw [e]
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (hp (b.coord i)) (hq (l.comp (B (b i))))

namespace HasPolynomialCoordinates
section Algebraic
variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H] {p r : E → F} {q : E → G}

theorem const (a : F) : HasPolynomialCoordinates (fun _ : E => a) :=
  fun l => const_mem_polynomialFunctions (l a)

theorem linear (L : E →ₗ[ℝ] F) : HasPolynomialCoordinates L :=
  fun l => dual_mem_polynomialFunctions (l.comp L)

theorem post (hp : HasPolynomialCoordinates p) (L : F →ₗ[ℝ] G) :
    HasPolynomialCoordinates (fun x => L (p x)) := fun l => hp (l.comp L)

theorem pull (hp : HasPolynomialCoordinates p) {s : F → ℝ} (hs : s ∈ polynomialFunctions F) :
    (fun x => s (p x)) ∈ polynomialFunctions E := by
  induction hs using Algebra.adjoin_induction with
  | mem l hl => obtain ⟨l, rfl⟩ := hl; exact hp l
  | algebraMap c => exact const_mem_polynomialFunctions c
  | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

theorem comp {s : F → G} (hs : HasPolynomialCoordinates s) (hp : HasPolynomialCoordinates p) :
    HasPolynomialCoordinates (fun x => s (p x)) := fun l => hp.pull (hs l)

theorem add (hp : HasPolynomialCoordinates p) (hr : HasPolynomialCoordinates r) :
    HasPolynomialCoordinates (fun x => p x + r x) := by
  intro l
  simp only [map_add]
  exact Subalgebra.add_mem _ (hp l) (hr l)

theorem sub (hp : HasPolynomialCoordinates p) (hr : HasPolynomialCoordinates r) :
    HasPolynomialCoordinates (fun x => p x - r x) := by
  intro l
  simp only [map_sub]
  exact Subalgebra.sub_mem _ (hp l) (hr l)

theorem pair (hp : HasPolynomialCoordinates p) (hq : HasPolynomialCoordinates q) :
    HasPolynomialCoordinates (fun x => (p x, q x)) := by
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
    (hp.post (LinearMap.inl ℝ F G)).add (hq.post (LinearMap.inr ℝ F G))

theorem sum {ι : Type*} (s : Finset ι) {a : ι → E → F}
    (ha : ∀ i ∈ s, HasPolynomialCoordinates (a i)) :
    HasPolynomialCoordinates (fun x => ∑ i ∈ s, a i x) := by
  intro l
  have he : (fun x => l (∑ i ∈ s, a i x)) = ∑ i ∈ s, fun x => l (a i x) := by
    ext x; simp only [map_sum, Finset.sum_apply]
  rw [he]
  exact Subalgebra.sum_mem _ fun i hi => ha i hi l

theorem pi {ι : Type*} [Fintype ι] {a : E → ι → F}
    (ha : ∀ i, HasPolynomialCoordinates (fun x => a x i)) : HasPolynomialCoordinates a := by
  classical
  have he : a = fun x => ∑ i, LinearMap.single ℝ (fun _ : ι => F) i (a x i) := by
    funext x; exact (Finset.univ_sum_single (a x)).symm
  rw [he]
  exact sum _ fun i _ => (ha i).post _

theorem bilinear [FiniteDimensional ℝ F] (hp : HasPolynomialCoordinates p)
    (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (hq : HasPolynomialCoordinates q) :
    HasPolynomialCoordinates (fun x => B (p x) (q x)) :=
  polynomialCoordinates E F G H B p q hp hq

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] {u v : E → A}

theorem mul (hu : HasPolynomialCoordinates u) (hv : HasPolynomialCoordinates v) :
    HasPolynomialCoordinates (fun x => u x * v x) := hu.bilinear (LinearMap.mul ℝ A) hv

theorem pow (hu : HasPolynomialCoordinates u) (n : ℕ) :
    HasPolynomialCoordinates (fun x => u x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (E := E) (1 : A))
  | succ n ih => simpa only [pow_succ] using ih.mul hu

end Algebraic

theorem contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : E → F} (hp : HasPolynomialCoordinates p) (x : E) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n p x := by
  let b := Module.finBasis ℝ F
  have he : p = fun y => ∑ i, b.coord i (p y) • b i := by
    funext y; exact (b.sum_repr _).symm
  rw [he]
  refine ContDiffAt.sum fun i _ => ?_
  have h := analyticOnNhd_comp_of_mem_polynomialFunctions
    (analyticOnNhd_id (𝕜 := ℝ) (s := Set.univ)) (hp (b.coord i)) x (Set.mem_univ _)
  exact h.contDiffAt.smul contDiffAt_const

end HasPolynomialCoordinates
end Langlands.RealReductive
