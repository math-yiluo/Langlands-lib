import Langlands.Stabilization.Local.LatticeDescent
import Langlands.Stabilization.Local.AffineRationalProof
import Mathlib.Tactic.Ring

/-! # Changing coroot denominators and projecting the Laurent numerator -/

noncomputable section
open Classical Complex
open scoped Real

namespace Langlands.Stabilization.Local.LatticeDescent
open Spectral

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V}

private theorem coordinate_period {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (i : Fin n) :
    ((2 * π) • b.coord i) ∈ periods (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span ℤ (Set.range b) at hx
  let μ := (2 * π) • b.coord i
  change ∃ a : ℤ, μ x = a * (2 * π)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    by_cases h : j = i
    · exact ⟨1, by simp [μ, h, Module.Basis.coord_apply]⟩
    · exact ⟨0, by simp [μ, Module.Basis.coord_apply, Ne.symm h]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨a + c, by rw [map_add, ha, hc, Int.cast_add, add_mul]⟩
  | smul k x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨k*a, by rw [map_zsmul, zsmul_eq_mul, ha, Int.cast_mul, mul_assoc]⟩

theorem separate (full : FullLattice Λ) {x : V} (hx : x ∉ Λ) :
    ∃ μ ∈ periods Λ, exp (imag μ x) ≠ 1 := by
  obtain ⟨n,b,rfl⟩ := full
  by_contra! he
  apply hx
  change x ∈ Submodule.span ℤ (Set.range b)
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp (he _ (coordinate_period b i))
  change I * ((2 * π * (b.coord i x) : ℝ) : ℂ) = _ at ha
  have hv : b.repr x i = (a : ℝ) := by
    apply mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ I_ne_zero
    rw [← b.coord_apply, ha]
    push_cast
    ring
  rw [hv, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem point_shift (l : V →ₗ[ℝ] ℂ) {μ : V →ₗ[ℝ] ℝ} (hm : μ ∈ periods Λ) :
    point Λ (l + imag μ) = point Λ l := by
  apply ((affineRational.{u,0}.1 Λ).2.1 _ _).mpr
  intro x
  obtain ⟨a, ha⟩ := hm x
  refine ⟨a, ?_⟩
  rw [LinearMap.add_apply, add_sub_cancel_left]
  change I * ((μ x : ℝ) : ℂ) = _
  rw [ha]
  push_cast
  ring

theorem project_fix (qs : List (Step Λ)) (f : Torus Λ → ℂ) :
    project qs (lift f) = lift f := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    funext l
    rw [project, ih, div_eq_iff (sub_ne_zero.mpr (Ne.symm q.ne))]
    simp only [lift, point_shift l q.mem]
    ring

private theorem project_append (p q : List (Step Λ)) (f : (V →ₗ[ℝ] ℂ) → ℂ) :
    project (p ++ q) f = project p (project q f) := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [List.cons_append, project, ih]

private theorem project_add (qs : List (Step Λ)) (f g : Torus Γ → ℂ) :
    project qs (lift (f + g)) = project qs (lift f) + project qs (lift g) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    funext l
    simp only [project, ih, Pi.add_apply]
    ring

private theorem project_smul (qs : List (Step Λ)) (a : ℂ) (f : Torus Γ → ℂ) :
    project qs (lift (a • f)) = a • project qs (lift f) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    funext l
    simp only [project, ih, Pi.smul_apply, smul_eq_mul]
    ring

private theorem project_eigen (qs : List (Step Λ)) (x : Γ) (l u : V →ₗ[ℝ] ℂ) :
    project qs (lift (monomial x)) (l + u) = exp (u x) * project qs (lift (monomial x)) l := by
  induction qs generalizing l with
  | nil => exact (exp_add (l x) (u x)).trans (mul_comm _ _)
  | cons q qs ih =>
    simp only [project]
    rw [add_right_comm l u, ih, ih]
    ring

private theorem regular_span {f : Torus Γ → ℂ} (hf : f ∈ regular Γ) :
    f ∈ Submodule.span ℂ (Set.range (monomial (Λ := Γ))) := by
  change f ∈ (Algebra.adjoin ℂ (Set.range (monomial (Λ := Γ)))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span] at hf
  refine Submodule.span_mono ?_ hf
  intro m hm
  induction hm using Submonoid.closure_induction with
  | mem m hm => exact hm
  | one =>
    refine ⟨0, ?_⟩
    funext z
    obtain ⟨_, l, rfl⟩ := z
    change exp (l 0) = 1
    rw [map_zero, exp_zero]
  | mul a b _ _ ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    refine ⟨x+y, ?_⟩
    funext z
    obtain ⟨_, l, rfl⟩ := z
    change exp (l (x.val + y.val)) = exp (l x) * exp (l y)
    rw [map_add, exp_add]

private theorem regular_project (full : FullLattice Λ) {f : Torus Γ → ℂ} (hf : f ∈ regular Γ) :
    ∀ qs : List (Step Λ), ∃ (p : List (Step Λ)) (g : Torus Λ → ℂ),
      g ∈ regular Λ ∧ project (p ++ qs) (lift f) = lift g := by
  have hspan := regular_span hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x,rfl⟩ := hm
    intro qs
    by_cases hx : x.val ∈ Λ
    · let y : Λ := ⟨x.val,hx⟩
      exact ⟨[], monomial y, monomial_regular y, project_fix qs (monomial y)⟩
    obtain ⟨μ,hμ,he⟩ := separate full hx
    let q : Step Λ := ⟨μ,hμ,_,he⟩
    refine ⟨[q], 0, zero_mem _, funext fun l => ?_⟩
    change project (q :: qs) (lift (monomial x)) l = 0
    simp only [project]
    rw [project_eigen, show exp (imag q.μ x) = q.c from rfl, sub_self, zero_div]
  | zero => exact fun qs => ⟨[], 0, zero_mem _, project_fix qs 0⟩
  | add f g _ _ hf hg =>
    intro qs
    obtain ⟨p,a,ha,he⟩ := hf qs
    obtain ⟨r,b,hb,hd⟩ := hg (p ++ qs)
    refine ⟨r ++ p, a + b, (regular Λ).add_mem ha hb, ?_⟩
    rw [List.append_assoc, project_add, hd, project_append, he, project_fix]
    rfl
  | smul c f _ hf =>
    intro qs
    obtain ⟨p,a,ha,he⟩ := hf qs
    exact ⟨p, c • a, (regular Λ).smul_mem ha c, by rw [project_smul, he]; rfl⟩

private theorem factor (x : Γ) (c : ℂ) (n : ℕ) :
    ∃ g ∈ regular Γ, ∀ l : V →ₗ[ℝ] ℂ,
      exp (l (n • x.val)) - c ^ n = (exp (l x) - c) * lift g l := by
  let X : regular Γ := ⟨monomial x, monomial_regular x⟩
  let C : regular Γ := ⟨fun _ => c, (regular Γ).algebraMap_mem c⟩
  obtain ⟨g,hg⟩ := sub_dvd_pow_sub_pow X C n
  refine ⟨g.val,g.property,fun l => ?_⟩
  rw [map_nsmul, nsmul_eq_mul, exp_nat_mul]
  have h := congrArg (fun z : regular Γ => z.val (point Γ l)) hg
  simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul, Pi.pow_apply,
    Pi.sub_apply, Pi.mul_apply] at h
  exact h

private theorem deep_factor {w ν : V →ₗ[ℝ] ℝ} {x : Γ} {y : Λ} {c : ℂ} {n : ℕ}
    (hn : 0 < n) (hy : y.val = n • x.val)
    (h : c ^ n = 0 ∨ (0 < w y ∧ ‖c ^ n‖ < Real.exp (ν y)) ∨
        (w y < 0 ∧ Real.exp (ν y) < ‖c ^ n‖)) :
    c = 0 ∨ (0 < w x ∧ ‖c‖ < Real.exp (ν x)) ∨ (w x < 0 ∧ Real.exp (ν x) < ‖c‖) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hy, map_nsmul, nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Real.exp_nat_mul, norm_pow] at h
  rcases h with h | ⟨hw,hν⟩ | ⟨hw,hν⟩
  · exact Or.inl (by_contra fun he => pow_ne_zero n he h)
  · exact Or.inr (Or.inl ⟨pos_of_mul_pos_right hw hpos.le,
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').mp hν⟩)
  · exact Or.inr (Or.inr ⟨neg_of_mul_neg_right hw hpos.le,
      (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (norm_nonneg _) hn.ne').mp hν⟩)

private theorem enlarge (hm : Multiples Γ Λ) {κ : Type u} {coroot : κ → V}
    {L : List (↥Γ × ℂ)} (hL : OnCorootRays coroot L) :
    ∃ K : List (↥Λ × ℂ), OnCorootRays coroot K ∧
      (∀ w ν, DeepShift w ν K → DeepShift w ν L) ∧
      ∃ d ∈ regular Γ, ∀ l, lift (denominator K) l = lift (denominator L) l * lift d l := by
  induction L with
  | nil => exact ⟨[], by simp [OnCorootRays], fun _ _ _ => by simp [DeepShift], 1,
      one_mem _, fun _ => (mul_one _).symm⟩
  | cons p L ih =>
    obtain ⟨K,hK,hdeep,d,hd,he⟩ := ih (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    obtain ⟨hx,i,s,hs,hx'⟩ := hL p List.mem_cons_self
    obtain ⟨n,hn,hn'⟩ := hm p.1
    let y : Λ := ⟨n • p.1.val,hn'⟩
    obtain ⟨g,hg,hg'⟩ := factor p.1 p.2 n
    refine ⟨(y,p.2 ^ n) :: K, ?_, ?_, _, (regular Γ).mul_mem hg hd, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have hpos : (0 : ℝ) < n := by exact_mod_cast hn
        have hy : y.val = (n : ℝ) • p.1.val := (Nat.cast_smul_eq_nsmul ℝ n p.1.val).symm
        refine ⟨?_,i,(n:ℝ) * s,mul_pos hpos hs, ?_⟩
        · intro e
          have hz : y.val = 0 := congrArg Subtype.val e
          rw [hy] at hz
          exact hx (Subtype.ext ((smul_eq_zero.mp hz).resolve_left hpos.ne'))
        · change y.val = _
          rw [hy,hx',mul_smul]
      · exact hK a ha
    · intro w ν hw a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact deep_factor (x := a.1) (y := y) hn rfl (hw _ List.mem_cons_self)
      · exact hdeep w ν (fun b hb => hw b (List.mem_cons_of_mem _ hb)) a ha
    · intro l
      change (exp (l (n • p.1.val)) - p.2 ^ n) * lift (denominator K) l =
        ((exp (l p.1) - p.2) * lift (denominator L) l) * (lift g l * lift d l)
      rw [hg', he]
      ring

private theorem project_ratio (qs : List (Step Λ)) {d : Torus Λ → ℂ} {f g : Torus Γ → ℂ}
    (he : ∀ l, lift d l ≠ 0 → lift f l * lift d l = lift g l) :
    ∀ l, lift d l ≠ 0 → project qs (lift f) l * lift d l = project qs (lift g) l := by
  induction qs with
  | nil => exact he
  | cons q qs ih =>
    intro l hl
    have h : lift d (l + imag q.μ) = lift d l := congrArg d (point_shift l q.mem)
    have h' := ih (l + imag q.μ) (by rwa [h])
    rw [h] at h'
    simp only [project]
    rw [← h', ← ih l hl]
    ring

theorem latticeDescent : LatticeDescentStatement.{u} := by
  rintro V _ _ Λ Γ full hm κ coroot L f hL ⟨g,hg,hf⟩
  obtain ⟨K,hK,hdeep,d,hd,he⟩ := enlarge hm hL
  have hn : ∀ l, lift (denominator K) l ≠ 0 → lift (denominator L) l ≠ 0 := by
    intro l h
    rw [he] at h
    exact left_ne_zero_of_mul h
  obtain ⟨qs,b,hb,hq⟩ := regular_project full ((regular Γ).mul_mem hg hd) []
  rw [List.append_nil] at hq
  refine ⟨K,hK,hdeep,hn,qs,b,hb, ?_⟩
  intro l hl
  rw [← hq]
  refine project_ratio qs (fun z hz => ?_) l hl
  rw [he, ← mul_assoc]
  exact congrArg (· * lift d z) (hf (point Γ z) (hn z hz))

end Langlands.Stabilization.Local.LatticeDescent
