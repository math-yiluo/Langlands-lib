import Langlands.Algebra.HarishChandra.WeylWallRoundTrip
import Langlands.Representation.RealReductive.CartanGeneralizedEigenvectors

/-! # Round trips on generalized Cartan eigenspaces -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.HarishChandra Finset
open scoped Classical

namespace Langlands.RealReductive

section Power

variable {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M]

/-- A polynomial that takes values zero and one to order `n` at the
respective points. -/
def cartanPrimaryProjector {R : Type*} [Ring R] (n : ℕ) (p : R) : R := 1 - (1 - p ^ n) ^ n

theorem map_cartanPrimaryProjector {R S : Type*} [Ring R] [Ring S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (f : F) (n : ℕ) (p : R) :
    f (cartanPrimaryProjector n p) = cartanPrimaryProjector n (f p) := by
  simp only [cartanPrimaryProjector, map_sub, map_pow, map_one]

theorem cartanPrimaryProjector_of_idempotent {R : Type*} [Ring R] {p : R}
    (hp : IsIdempotentElem p) {n : ℕ} (hn : n ≠ 0) : cartanPrimaryProjector n p = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [cartanPrimaryProjector, hp.pow_succ_eq, hp.one_sub.pow_succ_eq, sub_sub_cancel]

/-- A uniform exponent for all operators in the kernel of `χ` on `v`. -/
def IsCartanPrimaryVector (n : ℕ) (χ : A →ₐ[ℂ] ℂ) (v : M) : Prop :=
  ∀ a : A, χ a = 0 → a ^ n • v = 0

theorem cartanPrimaryProjector_smul {n : ℕ} {χ : A →ₐ[ℂ] ℂ} {v : M}
    (h : IsCartanPrimaryVector n χ v) (p : A) (P : Prop) [Decidable P]
    (hp : χ p = if P then 1 else 0) :
    cartanPrimaryProjector n p • v = if P then v else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP] at hp ⊢
    have he := h (1 - p ^ n) (by rw [map_sub, map_one, map_pow, hp, one_pow, sub_self])
    rw [cartanPrimaryProjector, sub_smul, one_smul, he, sub_zero]
  · rw [ite_eq_right hP] at hp ⊢
    have he := h p hp
    have ht (r : ℕ) : (1 - p ^ n) ^ r • v = v := by
      induction r with
      | zero => rw [pow_zero, one_smul]
      | succ r ih => rw [pow_succ', mul_smul, ih, sub_smul, one_smul, he, sub_zero]
    rw [cartanPrimaryProjector, sub_smul, one_smul, ht, sub_self]

end Power

section Translation

variable {E A M K : Type*} [AddCommGroup E] [Module ℂ E]
  [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M] [Module A M]
  [IsScalarTower ℂ A M] [Fintype K]
  (W : Subgroup (E ≃ₗ[ℂ] E)) [Fintype W] (Λ₀ Λ₁ : E) (μ : K → E)
  (ξ : E → A →ₐ[ℂ] ℂ) (L : E → M →ₗ[ℂ] M)

/-- Apply the tensor character and then the primary projector. Here `L`
models multiplication by the exponential of a weight. -/
def cartanPrimaryTranslation (n : ℕ) (a : K → ℂ) (p : A) (v : M) : M :=
  cartanPrimaryProjector n p • ∑ i, a i • L (μ i) v

local notation "N" => Fintype.card W

set_option maxHeartbeats 600000 in
theorem cartanPrimaryTranslation_roundTrip_component
    (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ) (α : E) (horb : ∃ t : W, t.val α = Λ₀)
    (a b : K → ℂ) (hab : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → a i * b i = 1)
    (p q : A)
    (hp : ∀ i, ξ (α - μ i) p = if ∃ s : W, s.val (α - μ i) = Λ₁ then 1 else 0)
    (hq : ∀ i j, ξ (α - μ i + μ j) q = if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then 1 else 0)
    (hshift : ∀ (β γ : E) (v : M), IsCartanPrimaryVector N (ξ β) v →
      IsCartanPrimaryVector N (ξ (β + γ)) (L γ v))
    (hinv : ∀ γ v, L γ (L (-γ) v) = v)
    (v : M) (hv : IsCartanPrimaryVector N (ξ α) v) :
    cartanPrimaryTranslation μ L N b q (cartanPrimaryTranslation (-μ) L N a p v) =
      ((univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) • v := by
  have h1 (i : K) : IsCartanPrimaryVector N (ξ (α - μ i)) (L (-μ i) v) := by
    rw [sub_eq_add_neg]
    exact hshift _ _ _ hv
  have h2 (i j : K) := hshift _ (μ j) _ (h1 i)
  have hc : ∀ (u : A) (c : ℂ) (y : M), u • c • y = c • u • y := by
    intro u c y
    simp only [← algebraMap_smul A c, ← mul_smul, mul_comm u]
  unfold cartanPrimaryTranslation
  simp only [Pi.neg_apply, smul_sum, hc, fun i => cartanPrimaryProjector_smul (h1 i) p _ (hp i)]
  rw [← card_weylFiber_eq_stabilizer W Λ₀ α horb,
    ← card_offWallWeights W Λ₀ Λ₁ μ hreg h α horb, Nat.cast_smul_eq_nsmul, ← sum_const]
  simp only [map_sum, smul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next hi =>
    obtain ⟨s, hs⟩ := hi
    have he : α - μ i = (s⁻¹ : W).val Λ₁ := s.val.eq_symm_apply.mpr hs
    obtain ⟨k, hk, hu⟩ := h s⁻¹
    have hi' : i = k := hu i (by rw [← he, sub_add_cancel]; exact horb)
    subst k
    rw [sum_eq_single i]
    · rw [map_smul, hc, cartanPrimaryProjector_smul (h2 i i) q _ (hq i i),
        ite_eq_left (by rw [sub_add_cancel]; exact horb), hinv, ← mul_smul,
        mul_comm, hab s⁻¹ i hk, one_smul]
    · intro j _ hj
      rw [map_smul, hc, cartanPrimaryProjector_smul (h2 i j) q _ (hq i j),
        ite_eq_right (fun ht => hj (hu j (by rw [← he]; exact ht))), smul_zero, smul_zero]
    · exact fun h => (h (mem_univ _)).elim
  next => simp

omit [IsScalarTower ℂ A M] [Algebra ℂ A] [Module ℂ E] [AddCommGroup E] in
theorem cartanPrimaryTranslation_sum {J : Type*} (s : Finset J) (v : J → M)
    (n : ℕ) (a : K → ℂ) (p : A) :
    cartanPrimaryTranslation μ L n a p (∑ j ∈ s, v j) =
      ∑ j ∈ s, cartanPrimaryTranslation μ L n a p (v j) := by
  simp only [cartanPrimaryTranslation, map_sum, smul_sum]
  rw [sum_comm]

/-- The round trip on an invariant eigenvector is multiplication by the
wall stabilizer order, even when the joint eigenvalue equations have
nilpotent parts. -/
theorem cartanPrimaryTranslation_roundTrip
    (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    (a b : K → ℂ) (hab : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → a i * b i = 1)
    (p q : A)
    (hp : ∀ (α : E), (∃ t : W, t.val α = Λ₀) →
      ∀ i, ξ (α - μ i) p = if ∃ s : W, s.val (α - μ i) = Λ₁ then 1 else 0)
    (hq : ∀ (α : E), (∃ t : W, t.val α = Λ₀) →
      ∀ i j, ξ (α - μ i + μ j) q = if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then 1 else 0)
    (hshift : ∀ (β γ : E) (v : M), IsCartanPrimaryVector N (ξ β) v →
      IsCartanPrimaryVector N (ξ (β + γ)) (L γ v))
    (hinv : ∀ γ v, L γ (L (-γ) v) = v)
    (action : W →* A ≃ₐ[ℂ] A)
    (hact : ∀ w : W, (ξ Λ₀).comp (action w).toAlgHom = ξ (w.val.symm Λ₀))
    (m : M) (heigen : IsInvariantCartanEigenvector action (ξ Λ₀) m) :
    cartanPrimaryTranslation μ L N b q (cartanPrimaryTranslation (-μ) L N a p m) =
      ((univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) • m := by
  obtain ⟨v, hsum, hv⟩ :=
    exists_sum_joint_generalizedEigenvectors_of_invariant_eigen action (ξ Λ₀) m heigen
  rw [← hsum, cartanPrimaryTranslation_sum, cartanPrimaryTranslation_sum, smul_sum]
  refine sum_congr rfl fun ψ hψ => ?_
  have he := hv ψ hψ
  obtain ⟨w, _, rfl⟩ := mem_image.mp hψ
  rw [hact] at he ⊢
  have hw : ∃ t : W, t.val (w.val.symm Λ₀) = Λ₀ := ⟨w, w.val.apply_symm_apply _⟩
  exact cartanPrimaryTranslation_roundTrip_component W Λ₀ Λ₁ μ ξ L hreg h _ hw a b hab
    p q (hp _ hw) (hq _ hw) hshift hinv _ he

end Translation

end Langlands.RealReductive
