import Langlands.Representation.RealReductive.GradedAdjointCentralizer
import Langlands.Representation.RealReductive.SplitComponentIntegralWeights
import Batteries.Tactic.OpenPrivate

/-! # Replacing a real adjoint grading by an integral one -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.RealGrading
open Langlands.Algebra AdjointCentralizer
open private exists_integral_exponent_coordinates from
  Langlands.Representation.RealReductive.SplitComponentIntegralWeights
variable {ι : Type*} [Fintype ι]

/-- An additive change of weights, taking integral values on a prescribed finite
family and preserving the signs of all its nonzero entries. -/
def IntegralOn (d : ι → ℝ) (f : ℝ →+ ℝ) : Prop :=
  (∀ i, ∃ k : ℤ, f (d i) = (k : ℝ)) ∧ ∀ i, d i ≠ 0 → 0 < f (d i) * d i

theorem exists_integralOn (d : ι → ℝ) : ∃ f, IntegralOn d f := by
  classical
  obtain ⟨n,c,g,hg,hc⟩ := exists_integral_exponent_coordinates d
  let F (t : Fin n → ℝ) (x : ℝ) := ∑ j, t j * g j x
  let S : Set (Fin n → ℝ) := ⋂ i : {i // d i ≠ 0}, {t | 0 < F t (d i) * d i}
  have hopen : IsOpen S := by
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    exact (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).mul
      continuous_const
  have hne : S.Nonempty := by
    refine ⟨c,Set.mem_iInter.mpr fun i => ?_⟩
    change 0 < (∑ j, c j * g j (d i)) * d i
    rw [hc]
    exact mul_self_pos.mpr i.prop
  have hd : DenseRange (fun t : Fin n → ℚ => fun j => (t j : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q,hq⟩ := hd.exists_mem_open hopen hne
  let N : ℕ := ∏ j, (q j).den
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ => Rat.den_pos (q j)
  have hscale (j : Fin n) : ∃ k : ℤ, (N : ℝ) * (q j : ℝ) = (k : ℝ) := by
    obtain ⟨m,hm⟩ : (q j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨(m : ℤ) * (q j).num, ?_⟩
    have hn : ((q j).den : ℝ) ≠ 0 := by exact_mod_cast (q j).den_ne_zero
    rw [hm,Nat.cast_mul,Rat.cast_def,Int.cast_mul,Int.cast_natCast,mul_comm _ (m : ℝ),
      mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ hn]
  let f : ℝ →+ ℝ :=
    { toFun := fun x => (N : ℝ) * F (fun j => (q j : ℝ)) x
      map_zero' := by simp [F]
      map_add' := by intros; simp [F,mul_add,Finset.sum_add_distrib] }
  refine ⟨f,?_,?_⟩
  · intro i
    choose k hk using hscale
    choose m hm using fun j => hg j i
    refine ⟨∑ j, k j * m j, ?_⟩
    change (N : ℝ) * ∑ j, (q j : ℝ) * g j (d i) = _
    simp only [Finset.mul_sum,← mul_assoc,hk,hm,Int.cast_sum,Int.cast_mul]
  · intro i hi
    change 0 < (N : ℝ) * F (fun j => (q j : ℝ)) (d i) * d i
    rw [mul_assoc]
    exact mul_pos hN (Set.mem_iInter.mp hq ⟨i,hi⟩)

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {T : L}
  {b : Module.Basis ι ℂ L} {d : ι → ℝ} (hb : ∀ i, ⁅T,b i⁆ = (d i : ℂ) • b i)
  (f : ℝ →+ ℝ)

/-- Apply the additive change to the eigenvalues on the given basis. -/
def regrade (b : Module.Basis ι ℂ L) (d : ι → ℝ) (f : ℝ →+ ℝ) : Module.End ℂ L :=
  b.constr ℂ fun i => (f (d i) : ℂ) • b i

omit [Fintype ι] in
theorem regrade_basis (i : ι) : regrade b d f (b i) = (f (d i) : ℂ) • b i :=
  b.constr_basis ℂ _ i

include hb

theorem regrade_eigen {x : L} {c : ℝ} (hx : ⁅T,x⁆ = (c : ℂ) • x) :
    regrade b d f x = (f c : ℂ) • x := by
  have hA : ∀ i, LieAlgebra.ad ℂ L T (b i) = (d i : ℂ) • b i := hb
  refine apply_of_mem_wt (w := fun i => f (d i)) (b := b) (regrade_basis f) ?_
  intro i hi
  exact mem_wt_of_apply_eq hA (c := c) (x := x) hx i (fun h => hi (congrArg f h))

theorem regrade_derivation (x y : L) :
    regrade b d f ⁅x,y⁆ = ⁅regrade b d f x,y⁆ + ⁅x,regrade b d f y⁆ := by
  have h (i j : ι) : regrade b d f ⁅b i,b j⁆ =
      ⁅regrade b d f (b i),b j⁆ + ⁅b i,regrade b d f (b j)⁆ := by
    have he : ⁅T,⁅b i,b j⁆⁆ = ((d i + d j : ℝ) : ℂ) • ⁅b i,b j⁆ := by
      rw [leibniz_lie,hb,hb,smul_lie,lie_smul,Complex.ofReal_add,add_smul]
    rw [regrade_eigen hb f he,map_add,Complex.ofReal_add,add_smul,regrade_basis,regrade_basis,
      smul_lie,lie_smul]
  rw [← b.sum_repr x,← b.sum_repr y]
  simp only [map_sum,sum_lie_sum,smul_lie,lie_smul,map_smul,h,smul_add,Finset.sum_add_distrib]

theorem ker_regrade (hf : IntegralOn d f) (x : L) :
    ⁅T,x⁆ = 0 ↔ regrade b d f x = 0 := by
  constructor
  · intro hx
    simpa only [map_zero,Complex.ofReal_zero,zero_smul] using
      regrade_eigen hb f (c := 0) (x := x) (by rw [hx,Complex.ofReal_zero,zero_smul])
  · intro hx
    have hA : ∀ i, LieAlgebra.ad ℂ L T (b i) = (d i : ℂ) • b i := hb
    have hD : ∀ i, regrade b d f (b i) = (f (d i) : ℂ) • b i := regrade_basis f
    have h := mem_wt_of_apply_eq (w := fun i => f (d i)) hD (c := 0) (x := x)
      (by rw [hx,Complex.ofReal_zero,zero_smul])
    have e := apply_of_mem_wt hA (c := 0) (x := x) fun i hi =>
      h i (left_ne_zero_of_mul (hf.2 i hi).ne')
    simpa only [LieAlgebra.ad_apply,Complex.ofReal_zero,zero_smul] using e

end

/-- An integral grading with the same zero space and signs on the eigenbasis. -/
theorem exists_integral_adjoint {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] {B : LinearMap.BilinForm ℝ 𝔤} {θ : 𝔤 → 𝔤}
    (h : IsPositiveAdjointForm B θ) {T : ℂ ⊗[ℝ] 𝔤} {b : Module.Basis ι ℂ (ℂ ⊗[ℝ] 𝔤)}
    {d : ι → ℝ} (hb : ∀ i, ⁅T,b i⁆ = (d i : ℂ) • b i) :
    ∃ H : ℂ ⊗[ℝ] 𝔤, (∀ x : ℂ ⊗[ℝ] 𝔤, ⁅T,x⁆ = 0 ↔ ⁅H,x⁆ = 0) ∧
      ∀ i, ∃ k : ℤ, ⁅H,b i⁆ = (k : ℂ) • b i ∧ (0 < d i ↔ 0 < k) := by
  obtain ⟨f,hf⟩ := exists_integralOn d
  obtain ⟨y,z,he⟩ := h.exists_eq_ad_of_complex_derivation _ (regrade_derivation hb f)
    fun x hx => (ker_regrade hb f hf _).mp (IsPositiveAdjointForm.lie_one_tmul_of_mem_center hx T)
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] z,fun x => (ker_regrade hb f hf x).trans
    (by rw [he]),fun i => ?_⟩
  obtain ⟨k,hk⟩ := hf.1 i
  refine ⟨k,?_,?_⟩
  · rw [← he,regrade_basis,hk,Complex.ofReal_intCast]
  · rw [← Int.cast_pos (R := ℝ),← hk]
    by_cases hi : d i = 0
    · rw [hi,map_zero]
    rcases mul_pos_iff.mp (hf.2 i hi) with h | h
    · exact iff_of_true h.2 h.1
    · exact iff_of_false (not_lt.mpr h.2.le) (not_lt.mpr h.1.le)

end Langlands.RealReductive.RealGrading
