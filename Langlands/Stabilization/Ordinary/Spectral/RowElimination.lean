import Langlands.Stabilization.Ordinary.Spectral.Elimination
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Elimination on the simultaneous kernel of orbital integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Stabilization.Ordinary.Spectral

open Function TestRestrictions

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}
  {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {R : Δ → T →ₗ[ℂ] ℂ}
  {W : Submodule ℂ T} {v : V} {A : Submodule ℂ (H v)} {φ : H v →ₗ[ℂ] ℂ}
  {K D : ∀ v, Submodule ℂ (H v)} {par : ∀ v, Set (Submodule ℂ (H v))}

/-- For each allowable replacement `z ↦ φ z • y`, each orbital integral on
products after replacement is a linear combination of the original rows. -/
def PreservesRows (p : MultilinearMap ℂ H T) (R : Δ → T →ₗ[ℂ] ℂ)
    (v : V) (φ : H v →ₗ[ℂ] ℂ) (A : Submodule ℂ (H v)) : Prop :=
  ∀ y ∈ A, ∀ δ, ∃ L ∈ Submodule.span ℂ (Set.range R),
    ∀ f, φ (f v) * R δ (p (update f v y)) = L (p f)

/-- Split the local identity on any finite list of factors of allowed
products. Each term has its own subspace for varying the output vector. -/
def LocalExpansion (p : MultilinearMap ℂ H T) (P : (∀ v, H v) → Prop)
    (R : Δ → T →ₗ[ℂ] ℂ) (v : V) (K : Submodule ℂ (H v))
    (par : Set (Submodule ℂ (H v))) : Prop :=
  ∀ s : Finset (H v), (∀ x ∈ s, ∃ f, P f ∧ f v = x) →
    ∃ (J : Type) (_ : Fintype J) (a : J → H v) (φ : J → H v →ₗ[ℂ] ℂ)
      (A : J → Submodule ℂ (H v)),
      (∀ x ∈ s, ∑ j, φ j x • a j = x) ∧
      ∀ j, a j ∈ A j ∧ (A j ≤ K ∨ A j ∈ par) ∧ PreservesRows p R v (φ j) (A j) ∧
        ∀ f, P f → φ j (f v) ≠ 0 → ∀ y ∈ A j, P (update f v y)

/-- Lemma 5.1 with arbitrary finite sums of products away from the chosen place. -/
def RemovePartial (p : MultilinearMap ℂ H T) (W : Submodule ℂ T) (v : V)
    (D : Submodule ℂ (H v)) (par : Set (Submodule ℂ (H v))) : Prop :=
  ∀ u ∈ Submodule.span ℂ (Set.range fun f => p.toLinearMap f v),
    ∀ A ∈ par, A ⊓ D ≤ W.comap u → A ≤ W.comap u

variable {I : Type*} [Fintype I]

/-- Row preservation is used on the whole sum. Its individual products
need not be in the simultaneous kernel. -/
theorem PreservesRows.sum (h : PreservesRows p R v φ A) (c : I → ℂ) (f : I → ∀ w, H w)
    (hR : ∀ δ, R δ (∑ i, c i • p (f i)) = 0) {y : H v} (hy : y ∈ A) (δ : Δ) :
    R δ (∑ i, (c i * φ (f i v)) • p (update (f i) v y)) = 0 := by
  obtain ⟨L, hL, he⟩ := h y hy δ
  let E : (T →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ (∑ i, c i • p (f i))
  have hker : Submodule.span ℂ (Set.range R) ≤ LinearMap.ker E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, rfl⟩
    exact hR d
  have hl : L (∑ i, c i • p (f i)) = 0 := hker hL
  simpa only [map_sum, map_smul, smul_eq_mul, mul_assoc, he] using hl

private theorem pure_of_fixed (b : V) (c : I → ℂ) (f : I → ∀ w, H w) (i : I)
    (h : ∀ v, v ≠ b → ∀ j k, f j v = f k v) :
    p (update (f i) b (∑ j, c j • f j b)) = ∑ j, c j • p (f j) := by
  change p.toLinearMap (f i) b (∑ j, c j • f j b) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : update (f i) b (f j b) = f j := by
    funext v
    by_cases hv : v = b
    · subst v; simp
    · rw [update_of_ne hv, h v hv i j]
  rw [map_smul, MultilinearMap.toLinearMap_apply, he]

private theorem eliminate_sum (b : V) (hDK : ∀ v, v ≠ b → D v ≤ K v)
    (hsplit : ∀ v, v ≠ b → LocalExpansion p P R v (K v) (par v))
    (hstep : ∀ v, v ≠ b → RemovePartial p W v (D v) (par v))
    (h0 : ∀ f, p f ∈ products p P → (∀ v, v ≠ b → f v ∈ K v) →
      (∀ δ, R δ (p f) = 0) → p f ∈ W)
    (s : Finset V) (hb : b ∉ s) (c : I → ℂ) (f : I → ∀ w, H w)
    (hf : ∀ i, c i ≠ 0 → P (f i))
    (hfixed : ∀ v, v ≠ b → v ∉ s → (∀ j k, f j v = f k v) ∧ (∀ j, f j v ∈ K v))
    (hR : ∀ δ, R δ (∑ i, c i • p (f i)) = 0) : (∑ i, c i • p (f i)) ∈ W := by
  classical
  induction s using Finset.induction_on generalizing c f with
  | empty =>
    by_cases h : ∃ i, c i ≠ 0
    · obtain ⟨i, _⟩ := h
      have he := pure_of_fixed (p := p) b c f i fun v hv => (hfixed v hv (by simp)).1
      rw [← he] at hR ⊢
      apply h0 _ _ _ hR
      · rw [he]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj : c j = 0
        · simp [hj]
        · exact Submodule.smul_mem _ _ (product_mem (hf j hj))
      · intro v hv
        rw [update_of_ne hv]
        exact (hfixed v hv (by simp)).2 i
    · push Not at h
      simp [h]
  | @insert v s hv ih =>
    have hvb : v ≠ b := fun he => hb (he ▸ Finset.mem_insert_self _ _)
    let t := (Finset.univ.filter fun i => c i ≠ 0).image fun i => f i v
    have ht : ∀ x ∈ t, ∃ g, P g ∧ g v = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨f i, hf i (Finset.mem_filter.mp hi).2, rfl⟩
    obtain ⟨J, _, a, φ, A, he, ha⟩ := hsplit v hvb t ht
    let u (j : J) := ∑ i, (c i * φ j (f i v)) • p.toLinearMap (f i) v
    have hu (j : J) (y : H v) : u j y = ∑ i, (c i * φ j (f i v)) • p (update (f i) v y) := by
      simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply]
    have hsum : ∑ j, u j (a j) = ∑ i, c i • p (f i) := by
      simp only [hu]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c i = 0
      · simp [hi]
      have hmem : f i v ∈ t := Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      have hh := congrArg (p.toLinearMap (f i) v) (he _ hmem)
      simp only [map_sum, map_smul, MultilinearMap.toLinearMap_apply, update_eq_self] at hh
      simp only [mul_smul, ← Finset.smul_sum, hh]
    rw [← hsum]
    refine Submodule.sum_mem W fun j _ => ?_
    obtain ⟨hj, hcase, hrow, hp⟩ := ha j
    have hgood : A j ⊓ K v ≤ W.comap (u j) := by
      rintro y ⟨hy, hky⟩
      rw [Submodule.mem_comap, hu]
      refine ih (fun h => hb (Finset.mem_insert_of_mem h)) _ _ ?_ ?_ (hrow.sum c f hR hy)
      · intro i hi
        exact hp _ (hf i (left_ne_zero_of_mul hi)) (right_ne_zero_of_mul hi) y hy
      · intro w hw hws
        by_cases h : w = v
        · subst w
          simp only [update_self]
          exact ⟨fun _ _ => trivial, fun _ => hky⟩
        · simpa only [update_of_ne h] using hfixed w hw (by simp [h, hws])
    rcases hcase with h | h
    · exact hgood ⟨hj, h hj⟩
    · have hum : u j ∈ Submodule.span ℂ (Set.range fun g => p.toLinearMap g v) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, rfl⟩)
      exact hstep v hvb _ hum _ h ((inf_le_inf_left _ (hDK v hvb)).trans hgood) hj

/-- One block `b` may be left intact, for example the product of the infinite
places. The remaining blocks are treated one at a time. -/
theorem eliminate_rows [Fintype V] (b : V) (hDK : ∀ v, v ≠ b → D v ≤ K v)
    (hsplit : ∀ v, v ≠ b → LocalExpansion p P R v (K v) (par v))
    (hstep : ∀ v, v ≠ b → RemovePartial p W v (D v) (par v))
    (h0 : ∀ f, p f ∈ products p P → (∀ v, v ≠ b → f v ∈ K v) →
      (∀ δ, R δ (p f) = 0) → p f ∈ W) :
    products p P ⊓ (⨅ δ, LinearMap.ker (R δ)) ≤ W := by
  rintro x ⟨hx, hR⟩
  obtain ⟨s, hs, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hx
  change (∑ i, c i • p i.val) ∈ ⨅ δ, LinearMap.ker (R δ) at hR
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hR
  refine eliminate_sum b hDK hsplit hstep h0 (Finset.univ.erase b) (by simp) c
    (fun i => i.val) (fun i _ => hs i.property) ?_ hR
  intro v hv h
  simp [hv] at h

/-- Use a stronger local requirement at one auxiliary place. This allows
`P` to specify a parabolic component there. -/
theorem eliminate_doubleZero [Fintype V] (b a : V) (ha : a ≠ b) {S F : Set V}
    (haF : a ∈ F) (hbS : b ∉ S) {C J : ∀ v, Submodule ℂ (H v)}
    (hC : products p P ≤ twoPlace p C) (hDK : ∀ v, v ≠ b → D v ≤ J v)
    (haD : J a ≤ D a) (hK : ∀ v ∈ S, J v ≤ K v)
    (hsplit : ∀ v, v ≠ b → LocalExpansion p P R v (J v) (par v))
    (hstep : ∀ v, v ≠ b → RemovePartial p W v (D v) (par v))
    (h0 : globalDoubleZero p (twoPlaceZero p C S K ⊓ (⨅ δ, LinearMap.ker (R δ))) F D ≤ W) :
    products p P ⊓ (⨅ δ, LinearMap.ker (R δ)) ≤ W := by
  refine eliminate_rows b hDK hsplit hstep ?_
  intro f hf hj hR
  apply h0
  refine product_mem (P := fun g => p g ∈ twoPlaceZero p C S K ⊓ (⨅ δ, LinearMap.ker (R δ)) ∧
    ∃ v ∈ F, g v ∈ D v) ⟨⟨⟨hC hf, ?_⟩, ?_⟩, a, haF, haD (hj a ha)⟩
  · exact product_mem (P := fun g => ∀ v ∈ S, g v ∈ K v)
      (fun v hv => hK v hv (hj v (fun h => hbS (h ▸ hv))))
  · change p f ∈ ⨅ δ, LinearMap.ker (R δ)
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hR

end Langlands.Stabilization.Ordinary.Spectral
