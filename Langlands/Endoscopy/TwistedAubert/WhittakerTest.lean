import Langlands.Representation.Jacquet.CharacterAveraging

/-! # Detecting Whittaker normalization by a single matrix coefficient -/

noncomputable section
namespace Langlands.Whittaker
open Langlands.Jacquet.Localization Compact
universe u v

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {N : Subgroup G} {χ : N →* ℂˣ} {ρ : Representation ℂ G V}

/-- After removal of the character, a matrix coefficient on `N` has
nonnegative real part, positive at the identity. Replacing the vector
by its transform under `S` leaves the coefficient on `N` unchanged. -/
def HasWhittakerTest (ρ : Representation ℂ G V) (N : Subgroup G) (χ : N →* ℂˣ)
    (S : V →ₗ[ℂ] V) : Prop :=
  ∃ (f : V →ₗ[ℂ] ℂ) (v : V), 0 < (f v).re ∧
    (∀ n : N, 0 ≤ ((χ n : ℂ)⁻¹ * f (ρ n v)).re) ∧
    ∀ n : N, f (ρ n (S v)) = f (ρ n v)

/-- Symmetrize a test vector for a twist-invariant functional. The involution
is needed only on `N`, and the operator on the representation can be arbitrary
away from the coefficient being tested. -/
theorem HasWhittakerTest.of_invariant {S : V →ₗ[ℂ] V} (θ : N → N)
    (hθ : Function.Involutive θ) (hχ : ∀ n, χ (θ n) = χ n)
    (f : V →ₗ[ℂ] ℂ) (ht : ∀ (n : N) x, f (ρ n (S x)) = f (ρ (θ n) x))
    (v : V) (hv : f v = 1) (hf : ∀ n : N, f (ρ n v) = 0 ∨ f (ρ n v) = χ n)
    (hid : θ 1 = 1) : HasWhittakerTest ρ N χ S := by
  have hp (n : N) : 0 ≤ ((χ n : ℂ)⁻¹ * f (ρ n v)).re := by
    rcases hf n with h|h
    · simp [h]
    · rw [h, inv_mul_cancel₀ (Units.ne_zero _)]
      simp
  have he : f (S v) = f v := by
    simpa only [hid, Subgroup.coe_one, map_one, Module.End.one_apply] using ht 1 v
  refine ⟨f, v + S v, ?_, ?_, ?_⟩
  · rw [map_add, he, hv, Complex.add_re, Complex.one_re]
    exact add_pos one_pos one_pos
  · intro n
    rw [map_add, map_add, ht, mul_add, Complex.add_re]
    refine add_nonneg (hp n) ?_
    simpa only [hχ] using hp (θ n)
  · intro n
    rw [ht, map_add, map_add, map_add, map_add, ht, ht, hθ n, add_comm]

private theorem test_orbitMean_ne_zero {H : Type u} [Group H] (π : Representation ℂ H V)
    (v : V) [Finite (orbit π v)] (f : V →ₗ[ℂ] ℂ) (hv : 0 < (f v).re)
    (hf : ∀ h, 0 ≤ (f (π h v)).re) :
    f (orbitMean π v) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite (orbit π v)
  have hsum : 0 < (∑ x : orbit π v, f x.val).re := by
    let R : ℂ →+ ℝ := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩
    change 0 < R (∑ x : orbit π v, f x.val)
    rw [map_sum]
    refine Finset.sum_pos' ?_ ⟨⟨v, 1, by simp⟩, Finset.mem_univ _, hv⟩
    intro x _
    obtain ⟨g,hg⟩ := x.property
    rw [← hg]
    exact hf g
  rw [orbitMean_eq_smul_sum, map_smul, map_sum, smul_eq_mul]
  apply mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  intro hz
  simp [hz] at hsum

private theorem mem_relations_of_vanish {v : V}
    (h : ∀ ℓ : functionals N χ ρ, ℓ.val v = 0) :
    v ∈ relations ρ N χ := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hf
  refine h ⟨f, fun n w => ?_⟩
  have he : f (ρ n w - (χ n : ℂ) • w) = 0 := hker (sub_mem_relations ρ N χ n w)
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a one-dimensional space of Whittaker functionals, the matrix coefficient
test determines the scalar on that line by compact character averages. -/
theorem HasWhittakerTest.fixes {S : V →ₗ[ℂ] V} (test : HasWhittakerTest ρ N χ S)
    (hρ : IsSmooth ρ) (hχ : IsOpen (χ.ker : Set N))
    (U : ℕ → OpenSubgroup N) (hU : ∀ k, IsCompact (U k : Set N))
    (hm : Monotone U) (hc : ∀ n : N, ∃ k, n ∈ U k)
    (line : Nonempty (functionals N χ ρ ≃ₗ[ℂ] ℂ))
    (hS : ∀ ℓ : functionals N χ ρ, ℓ.val.comp S ∈ functionals N χ ρ)
    (ℓ : functionals N χ ρ) (x : V) : ℓ.val (S x) = ℓ.val x := by
  obtain ⟨f,v,hv,hf,he⟩ := test
  obtain ⟨e⟩ := line
  let L := e.symm 1
  have hmul (a : functionals N χ ρ) : a = e a • L := by
    apply e.injective
    rw [map_smul, show e L = 1 from e.apply_symm_apply _, smul_eq_mul, mul_one]
  let T : functionals N χ ρ := ⟨_, hS L⟩
  let c := e T
  have ht (y : V) : L.val (S y) = c * L.val y :=
    congrArg (fun a : functionals N χ ρ => a.val y) (hmul T)
  have hr : S v - c • v ∈ relations ρ N χ := by
    apply mem_relations_of_vanish
    intro a
    rw [hmul a, Submodule.coe_smul, LinearMap.smul_apply,
      map_sub, map_smul, ht, smul_eq_mul, smul_eq_mul, sub_self, mul_zero]
  obtain ⟨k,hk⟩ := eventually_characterAverage_eq_zero hρ hχ U hU hm hc hr
  let P := characterAverage hρ hχ (U k) (hU k)
  have hn : f (P v) ≠ 0 := by
    let _ := finite_orbit_twistedRestriction hρ hχ (U k) (hU k) v
    refine test_orbitMean_ne_zero ((twistedRestriction ρ N χ).comp (U k).toSubgroup.subtype)
      v f hv fun g => ?_
    change 0 ≤ (f (twistedRestriction ρ N χ g.val v)).re
    rw [twistedRestriction_apply, map_smul, smul_eq_mul]
    exact hf g.val
  have hzero : f (S v - v) = 0 := by
    simpa only [Subgroup.coe_one, map_one, Module.End.one_apply, map_sub, sub_eq_zero] using he 1
  have hp : f (P (S v - v)) = 0 := by
    refine (apply_characterAverage hρ hχ (U k) (hU k) f _ ?_).trans hzero
    intro n _
    rw [map_sub, map_sub, he, sub_self, hzero, mul_zero]
  have hp' : P (S v - c • v) = 0 := hk k le_rfl
  rw [map_sub, map_smul, sub_eq_zero] at hp'
  rw [map_sub, map_sub, hp', map_smul, smul_eq_mul, sub_eq_zero] at hp
  have h1 : c = 1 := mul_right_cancel₀ hn (hp.trans (one_mul _).symm)
  rw [hmul ℓ, Submodule.coe_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    ht, h1, one_mul]

end Langlands.Whittaker
