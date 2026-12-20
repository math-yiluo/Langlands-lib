import Langlands.LinearAlgebra.InvariantsLocalization

/-! # Descent to finite group invariants in long exact rows by averaging -/

set_option autoImplicit false

namespace Langlands.LinearAlgebra

universe u v w

/-- Averaging over a finite group in characteristic zero: a fixed vector in the image of
an equivariant linear map is the image of a fixed vector. -/
theorem exists_fixed_preimage_of_equivariant {K : Type*} [Field K] [CharZero K]
    {Γ : Type*} [Group Γ] [Finite Γ] {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (ρ : Γ →* Module.End K M) (σ : Γ →* Module.End K N)
    (T : M →ₗ[K] N) (hT : ∀ p, σ p ∘ₗ T = T ∘ₗ ρ p) {w : N} (hw : ∀ p, σ p w = w)
    {z : M} (hz : T z = w) : ∃ z', (∀ p, ρ p z' = z') ∧ T z' = w := by
  classical
  let _ := Fintype.ofFinite Γ
  have hcard : (Fintype.card Γ : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card Γ : K)⁻¹ • ∑ p : Γ, ρ p z, fun q => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    simpa only [map_mul, Module.End.mul_apply] using
      (Group.mulLeft_bijective q).sum_comp (fun p => ρ p z)
  · have h1 (p : Γ) : T (ρ p z) = w := by
      rw [← LinearMap.comp_apply, ← hT p, LinearMap.comp_apply, hz, hw]
    rw [map_smul, map_sum]
    simp only [h1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- For a map from a long exact row into a long exact row with a compatible action of a
finite group, over a field of characteristic zero: if the first and third maps identify
their sources with the fixed subspaces, then so does the middle map. -/
theorem invariantsLocalization : InvariantsLocalizationStatement.{u, v, w} := by
  intro K _ _ Γ _ _ A B C A' B' C' r s a b c α β γ hrs hs hb ha hc i
  obtain ⟨hf, hg, hδ⟩ := hrs
  refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · -- Injectivity of `b i`.
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : r.g i x = 0 := (hc i).1 (by
      rw [← LinearMap.comp_apply, hg i, LinearMap.comp_apply, hx, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := (r.exact_fg i x).1 h1
    have h2 : s.f i (a i y) = 0 := by
      rw [← LinearMap.comp_apply, ← hf i, LinearMap.comp_apply, hx]
    have hi : i - 1 + 1 = i := sub_add_cancel i 1
    obtain ⟨z, hz⟩ := (s.exact_δf (i - 1) i hi (a i y)).1 h2
    obtain ⟨z', hz'fix, hz'⟩ := exists_fixed_preimage_of_equivariant (γ (i - 1)) (α i)
      (s.δ (i - 1) i hi) (fun p => (hs p).2.2 (i - 1) i hi)
      (((ha i).2 (a i y)).1 ⟨y, rfl⟩) hz
    obtain ⟨u, rfl⟩ := ((hc (i - 1)).2 z').2 hz'fix
    have h3 : r.δ (i - 1) i hi u = y := (ha i).1 (by
      rw [← LinearMap.comp_apply, hδ (i - 1) i hi, LinearMap.comp_apply, hz'])
    rw [← h3]
    exact (r.exact_δf (i - 1) i hi).apply_apply_eq_zero u
  · -- The image of `b i` is fixed.
    rintro ⟨x, rfl⟩ p
    exact hb i p x
  · -- Every fixed vector lies in the image of `b i`.
    intro hv
    have h1 (p : Γ) : γ i p (s.g i v) = s.g i v := by
      rw [← LinearMap.comp_apply, (hs p).2.1 i, LinearMap.comp_apply, hv]
    obtain ⟨u, hu⟩ := ((hc i).2 (s.g i v)).2 h1
    have h2 : r.δ i (i + 1) rfl u = 0 := (ha (i + 1)).1 (by
      rw [← LinearMap.comp_apply, hδ i (i + 1) rfl, LinearMap.comp_apply, hu, map_zero,
        (s.exact_gδ i (i + 1) rfl).apply_apply_eq_zero v])
    obtain ⟨x, rfl⟩ := (r.exact_gδ i (i + 1) rfl u).1 h2
    have h3 : s.g i (v - b i x) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply (s.g i), ← hg i, LinearMap.comp_apply, hu,
        sub_self]
    obtain ⟨y', hy'⟩ := (s.exact_fg i (v - b i x)).1 h3
    have h4 (p : Γ) : β i p (v - b i x) = v - b i x := by
      rw [map_sub, hv, hb]
    obtain ⟨y'', hy''fix, hy''⟩ := exists_fixed_preimage_of_equivariant (α i) (β i)
      (s.f i) (fun p => (hs p).1 i) h4 hy'
    obtain ⟨y, rfl⟩ := ((ha i).2 y'').2 hy''fix
    refine ⟨x + r.f i y, ?_⟩
    rw [map_add, ← LinearMap.comp_apply (b i), hf i, LinearMap.comp_apply, hy'',
      add_sub_cancel]

end Langlands.LinearAlgebra
