import Langlands.Representation.RealReductive.VoganLieImaginary
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive

/-! # Computing the real grading constraint in an arbitrary eigenbasis -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Algebra.LieWeightProjection
open LieAlgebra LieModule UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i j k
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {J : Type j}

/-- A basis in which the adjoint action of `x` is diagonal with real entries. -/
def IsRealAdBasis (x : L) (b : Module.Basis J ℂ L) (d : J → ℝ) : Prop :=
  ∀ a, ⁅x,b a⁆ = (d a : ℂ) • b a

variable {x : L} {b : Module.Basis J ℂ L} {d : J → ℝ} (h : IsRealAdBasis x b d)
include h

theorem IsRealAdBasis.ker (y : L) (hy : ⁅x,⁅x,y⁆⁆ = 0) : ⁅x,y⁆ = 0 := by
  have he (a : J) : b.coord a ∘ₗ ad ℂ L x = (d a : ℂ) • b.coord a := by
    refine b.ext fun q => ?_
    change b.coord a ⁅x,b q⁆ = (d a : ℂ) • b.coord a (b q)
    rw [h q,map_smul]
    obtain rfl | hne := eq_or_ne q a
    · rfl
    · simp [Module.Basis.coord_apply,Module.Basis.repr_self,hne.symm]
  apply b.repr.injective
  ext a
  rw [map_zero,Finsupp.zero_apply]
  change b.coord a ⁅x,y⁆ = 0
  have hc (z : L) : b.coord a ⁅x,z⁆ = (d a : ℂ) * b.coord a z := LinearMap.congr_fun (he a) z
  have hz := hc ⁅x,y⁆
  rw [hy,map_zero] at hz
  rcases mul_eq_zero.mp hz.symm with ha|ha
  · rw [hc,ha,zero_mul]
  · exact ha

theorem IsRealAdBasis.real_eigenvalue {y : L} {c : ℂ} (hy : y ≠ 0) (he : ⁅x,y⁆ = c • y) :
    c.im = 0 := by
  have hm := mem_eigenSpan_of_ad b (fun a => (d a : ℂ)) x h c he
  by_contra hn
  have hs : {a | (d a : ℂ) = c} = ∅ := by
    ext a
    exact iff_of_false (fun ha => hn ((congrArg Complex.im ha).symm.trans (Complex.ofReal_im _)))
      (Set.notMem_empty _)
  rw [hs,Set.image_empty,Submodule.span_empty,Submodule.mem_bot] at hm
  exact hy hm

private theorem diagonal_apply (f : ℝ → ℂ) {y : L} {r : ℝ} (he : ⁅x,y⁆ = (r : ℂ) • y) :
    b.constr ℂ (fun a => f (d a) • b a) y = f r • y := by
  have hm := mem_eigenSpan_of_ad b (fun a => (d a : ℂ)) x h (r : ℂ) he
  clear he
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    rw [Module.Basis.constr_basis,Complex.ofReal_injective ha]
  | zero => rw [map_zero,smul_zero]
  | add z t _ _ hz ht => rw [map_add,hz,ht,smul_add]
  | smul c z _ hz => rw [map_smul,hz,smul_comm]

omit h in
private theorem trace_diagonal [Fintype J] (T : Module.End ℂ L) (s : J → ℂ)
    (he : ∀ a, T (b a) = s a • b a) : LinearMap.trace ℂ L T = ∑ a, s a := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,he,map_smul,Module.Basis.repr_self,
    Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

/-- The trace of a function of the diagonal operator counts all eigenvalues
with their multiplicities independently of the basis. -/
theorem IsRealAdBasis.sum_eq [Fintype J] {K : Type k} [Fintype K]
    {b' : Module.Basis K ℂ L} {d' : K → ℝ} (h' : IsRealAdBasis x b' d') (f : ℝ → ℂ) :
    ∑ a, f (d a) = ∑ a, f (d' a) := by
  let T := b.constr ℂ (fun a => f (d a) • b a)
  exact (trace_diagonal (b := b) T (fun a => f (d a)) (fun a => b.constr_basis _ _ _)).symm.trans
    (trace_diagonal (b := b') T (fun a => f (d' a)) (fun a => diagonal_apply h f (h' a)))

variable [FiniteDimensional ℂ L] [HasCentralRadical ℂ L]

theorem IsRealAdBasis.exists_cartan :
    ∃ (H : LieSubalgebra ℂ L) (X : H) (B : WeightBasis H),
      IsSplitCartan H ∧ (X : L) = x ∧ RealGrading B X := by
  obtain ⟨H,hH,hx⟩ := exists_isCartanSubalgebra_mem (K := ℂ) x h.ker
  have hC := splitCartanOfReductive L H hH
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  let X : H := ⟨x,hx⟩
  refine ⟨H,X,B,hC,rfl,fun a => ?_⟩
  exact h.real_eigenvalue (B.b.ne_zero a) ((mem_weightSpace _ _).mp (B.mem a) X)

omit h [FiniteDimensional ℂ L] [HasCentralRadical ℂ L] in
theorem RealGrading.half_sum {H : LieSubalgebra ℂ L} {X : H} {B : WeightBasis H}
    (hr : RealGrading B X) [Fintype J] (hb : IsRealAdBasis (X : L) b d) :
    (B.rho X X).re = (∑ a, max (d a) 0) / 2 := by
  classical
  have he : IsRealAdBasis (X : L) B.b (fun a => (B.w a X).re) := hr.eigen
  have hs := he.sum_eq hb (fun r => (max r 0 : ℝ))
  have ht := congrArg Complex.re hs
  simp only [Complex.re_sum,Complex.ofReal_re] at ht
  rw [← ht,WeightBasis.rho,LinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div,
    LinearMap.sum_apply,Complex.div_ofNat_re,Complex.re_sum,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ha
  · exact (max_eq_left ha.le).symm
  · exact (max_eq_right (not_lt.mp ha)).symm

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}
  {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}

/-- The real part of the covariance value cancels half the sum of the
positive eigenvalues in the chosen basis. -/
theorem real_shift_zero_of_basis [Fintype J] {K : LieSubalgebra ℂ L} {μ : Module.Dual ℂ K}
    (hK : IsSplitCartan K) (hμ : IsHarishChandraParameter K μ ψ)
    (him : ImaginaryOnDerived μ)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v)
    (hd : x ∈ derivedSeries ℂ L 1) (hx : x ∈ A)
    (hn : ∀ (y : L) (r : ℝ), r < 0 → ⁅x,y⁆ = (r : ℂ) • y → y ∈ A ∧ χ y = 0)
    (hc : ¬ C.Acyclic A χ) : (χ x).re + (∑ a, max (d a) 0) / 2 = 0 := by
  obtain ⟨H,X,B,hH,rfl,hB⟩ := h.exists_cartan
  rw [← hB.half_sum h]
  exact C.real_shift_zero hK hμ him hs hH hB hd hx hn hc

end Langlands.RealReductive.VoganLieResolution
