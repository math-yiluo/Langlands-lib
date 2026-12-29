import Langlands.Stabilization.Ordinary.Spectral.Torus
import Mathlib.Algebra.Polynomial.Roots

/-! # A common scalar for a periodic action on a family of torus traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter Topology
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Torus

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]

/-- Finite complex linear combinations of continuous circle characters. -/
def IsCharacterSum (p : T → ℂ) : Prop :=
  ∃ (n : ℕ) (χ : Fin n → T →* Circle) (a : Fin n → ℂ),
    (∀ i, Continuous (χ i)) ∧ ∀ x, p x = ∑ i, a i * (χ i x : ℂ)

omit [IsTopologicalGroup T] in
theorem IsCharacterSum.continuous {p : T → ℂ} (hp : IsCharacterSum p) : Continuous p := by
  obtain ⟨n, χ, a, hc, h⟩ := hp
  rw [funext h]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_subtype_val.comp (hc i))

variable [PreconnectedSpace T]

private theorem extend_sum {ι : Type*} (s : Finset ι) (χ : ι → T →* Circle) (a : ι → ℂ)
    (U : Set T) (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ x ∈ U, ∑ i ∈ s, a i * (χ i x : ℂ) = 0) :
    ∀ x, ∑ i ∈ s, a i * (χ i x : ℂ) = 0 := by
  induction s using Finset.induction_on generalizing U a with
  | empty => simp
  | @insert j s hj ih =>
    let p := fun x => ∑ i ∈ insert j s, a i * (χ i x : ℂ)
    let K : Subgroup T :=
      { carrier := {g | ∀ x, p (g * x) = (χ j g : ℂ) * p x}
        one_mem' := by intro x; simp
        mul_mem' := by
          intro g k hg hk x
          rw [mul_assoc, hg, hk, map_mul, Circle.coe_mul, mul_assoc]
        inv_mem' := by
          intro g hg x
          apply mul_left_cancel₀ (Circle.coe_ne_zero (χ j g))
          rw [← hg, mul_inv_cancel_left, ← mul_assoc, ← Circle.coe_mul,
            ← map_mul, mul_inv_cancel, map_one, Circle.coe_one, one_mul] }
    obtain ⟨x₀, hx₀⟩ := hu
    have hopen : IsOpen (K : Set T) := by
      apply K.isOpen_of_mem_nhds (g := 1)
      have hv : IsOpen {g : T | g * x₀ ∈ U} := ho.preimage (continuous_id.mul continuous_const)
      refine Filter.mem_of_superset (hv.mem_nhds (show 1 * x₀ ∈ U by simpa using hx₀)) ?_
      intro g hg
      let b := fun i => a i * ((χ i g : ℂ) - (χ j g : ℂ))
      have he (x : T) : p (g * x) - (χ j g : ℂ) * p x = ∑ i ∈ s, b i * (χ i x : ℂ) := by
        unfold p
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj]
        simp only [map_mul, Circle.coe_mul]
        rw [show a j * ((χ j g : ℂ) * (χ j x : ℂ)) -
          (χ j g : ℂ) * (a j * (χ j x : ℂ)) = 0 by ring, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b]
        ring
      have hzero := ih b (U ∩ (fun x => g * x) ⁻¹' U)
        (ho.inter (ho.preimage (continuous_const.mul continuous_id))) ⟨x₀, hx₀, hg⟩
        (fun x hx => by rw [← he, show p (g * x) = 0 from h _ hx.2,
          show p x = 0 from h _ hx.1, mul_zero, sub_zero])
      exact fun x => sub_eq_zero.mp ((he x).trans (hzero x))
    have hcl : IsClopen (K : Set T) := ⟨K.isClosed_of_isOpen hopen, hopen⟩
    have hu := hcl.eq_univ ⟨1, K.one_mem⟩
    intro x
    have hx : x * x₀⁻¹ ∈ (K : Set T) := by rw [hu]; exact Set.mem_univ _
    change p x = 0
    have hval : p (x * x₀⁻¹ * x₀) = (χ j (x * x₀⁻¹) : ℂ) * p x₀ := hx x₀
    rwa [inv_mul_cancel_right, show p x₀ = 0 from h _ hx₀, mul_zero] at hval

theorem IsCharacterSum.eq_zero {p : T → ℂ} (hp : IsCharacterSum p)
    {U : Set T} (ho : IsOpen U) (hu : U.Nonempty) (h : ∀ t ∈ U, p t = 0) : p = 0 := by
  obtain ⟨n, χ, a, _, he⟩ := hp
  ext t
  exact (he t).trans (extend_sum Finset.univ χ a U ho hu (fun x hx => (he x).symm.trans (h x hx)) t)

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (φ : T → E →ₗ[ℂ] ℂ)
  (hφ : ∀ f, IsCharacterSum (fun t => φ t f))

include hφ in
private theorem simultaneous_nonzero (s : Finset ℂ) (g : ℂ → E)
    (hg : ∀ c ∈ s, ∃ t, φ t (g c) ≠ 0) {U : Set T} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ t ∈ U, ∀ c ∈ s, φ t (g c) ≠ 0 := by
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨hu.choose, hu.choose_spec, by simp⟩
  | @insert c s hc ih =>
    let V := {t | φ t (g c) ≠ 0}
    have hv : IsOpen V := isOpen_ne_fun (hφ (g c)).continuous continuous_const
    have hne : (U ∩ V).Nonempty := by
      by_contra hn
      have he := (hφ (g c)).eq_zero ho hu (fun t ht => by
        by_contra h
        exact hn ⟨t, ht, h⟩)
      obtain ⟨t, ht⟩ := hg c (Finset.mem_insert_self _ _)
      exact ht (congrFun he t)
    obtain ⟨t, ht, h⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) (ho.inter hv) hne
    refine ⟨t, ht.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ht.2
    · exact h i hi

include hφ in
/-- A pointwise scalar action on a regular family has a single scalar if
every test is periodic under the action. The periods may depend on the test. -/
theorem common_scalar_of_periodic (r : E → E) (hr : ∀ f, ∃ n : ℕ, 0 < n ∧ r^[n] f = f)
    (ha : ∀ t, ∃ c : ℂ, ∀ f, φ t (r f) = c * φ t f) :
    ∃ c : ℂ, ∀ t f, φ t (r f) = c * φ t f := by
  by_cases hz : ∀ t f, φ t f = 0
  · exact ⟨0, fun t f => by rw [hz, zero_mul]⟩
  push Not at hz
  obtain ⟨t₀, f, hne⟩ := hz
  obtain ⟨n, hn, hp⟩ := hr f
  by_contra! h
  choose u g hg using h
  let U := {t | φ t f ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (hφ f).continuous continuous_const
  obtain ⟨t, ht, he⟩ := simultaneous_nonzero φ hφ (Polynomial.nthRootsFinset n (1 : ℂ))
    (fun c => r (g c) - c • g c) (fun c _ => ⟨u c, by
      rw [map_sub, map_smul, smul_eq_mul]
      exact sub_ne_zero.mpr (hg c)⟩) ho ⟨t₀, hne⟩
  obtain ⟨c, hc⟩ := ha t
  have hi (m : ℕ) : φ t (r^[m] f) = c ^ m * φ t f := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', hc, ih, pow_succ', mul_assoc]
  have hroot : c ^ n = 1 := by
    apply mul_right_cancel₀ (show φ t f ≠ 0 from ht)
    rw [← hi, hp, one_mul]
  apply he c ((Polynomial.mem_nthRootsFinset hn _).mpr hroot)
  rw [map_sub, map_smul, smul_eq_mul, hc, sub_self]

end Langlands.Stabilization.Ordinary.Spectral.Torus
