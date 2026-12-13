import Langlands.Representation.RealReductive.SchmidCartanNormalDerivative
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Bounded exponents under translation across a Cartan chamber -/

set_option autoImplicit false

namespace Langlands.RealReductive

section

variable {W E ι : Type*} [Finite W] [AddCommGroup E] [Module ℝ E]

/-- The normalized chamber walls, reflection laws and sign compatibility
used in translating a Cartan numerator. -/
structure CartanChamberTranslation (α : ι → E →ₗ[ℝ] ℝ) (N : ι → E) (s : ι → W → W)
    (seed target : W → E →ₗ[ℝ] ℝ) : Prop where
  hn : ∀ i, α i (N i) = 1
  hcross : ∀ i j, i ≠ j → α j (N i) ≤ 0
  hint : ∃ H, ∀ i, 0 < α i H
  hdual : ∀ w, target w ≠ 0 → ∃ D, 0 < seed w D ∧
      ∀ i, 0 ≤ seed w (N i) → 0 ≤ α i D
  hs : ∀ i w X, seed (s i w) X = seed w X - 2 * α i X * seed w (N i)
  ht : ∀ i w X, target (s i w) X = target w X - 2 * α i X * target w (N i)
  hsign : ∀ i w, seed w (N i) < 0 → target w (N i) ≤ 0

/-- The nonzero coefficients have nonpositive translated rates on the closed
chamber. The matching hypothesis is the consequence of wall matching when
terms with growing translated tangential exponent vanish on the adjacent,
more compact Cartan. The normals are normalized by `α i (N i) = 1`. -/
theorem translatedCartanRate_nonpos_of_wall_matching
    (α : ι → E →ₗ[ℝ] ℝ) (N : ι → E) (s : ι → W → W)
    (seed target : W → E →ₗ[ℝ] ℝ) (c : W → ℂ)
    (geom : CartanChamberTranslation α N s seed target)
    (hbound : ∀ w, c w ≠ 0 → ∀ X, (∀ i, 0 ≤ α i X) → seed w X ≤ 0)
    (hmatch : ∀ i w X, (∀ j, 0 ≤ α j X) → α i X = 0 → 0 < target w X →
      c w = c (s i w))
    (w : W) (hw : c w ≠ 0) (Y : E) (hY : ∀ i, 0 ≤ α i Y) : target w Y ≤ 0 := by
  classical
  obtain ⟨hn, hcross, hint, hdual, hs, ht, hsign⟩ := geom
  let := Fintype.ofFinite W
  by_contra! hpos
  obtain ⟨H, hH⟩ := hint
  let S := Finset.univ.filter fun k => c k ≠ 0 ∧ 0 < target k Y
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S (fun k => seed k H)
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hpos⟩⟩
  obtain ⟨hck, htk⟩ := (Finset.mem_filter.mp hk).2
  have hneg : ∃ i, seed k (N i) < 0 := by
    by_contra! h
    obtain ⟨D, hD, hα⟩ := hdual k (by intro e; rw [e] at htk; exact lt_irrefl _ htk)
    exact hD.not_ge (hbound k hck D fun i => hα i (h i))
  obtain ⟨i, hi⟩ := hneg
  have hti := hsign i k hi
  have hproj (j : ι) : 0 ≤ α j (Y - α i Y • N i) := by
    rw [map_sub, map_smul, smul_eq_mul]
    by_cases e : i = j
    · subst j
      simp [hn]
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (hY i) (hcross i j e)).trans (hY j))
  have he := hmatch i k _ hproj (by simp [hn]) (by
    rw [map_sub, map_smul, smul_eq_mul]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (hY i) hti).trans_lt htk))
  have hmem : s i k ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hck, ?_⟩
    rw [ht]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by have := hY i; positivity) hti).trans_lt htk)
  have hle : seed (s i k) H ≤ seed k H := hmax _ hmem
  rw [hs] at hle
  have hlt : 2 * α i H * seed k (N i) < 0 := mul_neg_of_pos_of_neg (by have := hH i; positivity) hi
  exact hle.not_gt (by simpa using sub_lt_sub_left hlt (seed k H))

end

open Filter
open scoped Topology

section

variable {W V : Type*} [Fintype W] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Polynomial growth of a finite exponential expansion on rays from an open
patch rules out positive real parts in the direction of the rays. The individual
complex frequencies may have equal values in the ray direction. -/
theorem cartanRate_nonpos_of_ray_growth
    (Λ : W → V →ₗ[ℝ] ℂ) (hinj : Function.Injective Λ) (c : W → ℂ)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) (Y : V)
    (hgrowth : ∀ x ∈ U, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖∑ k, c k * Complex.exp (Λ k (x + t • Y))‖ ≤ C * t ^ n)
    (w : W) (hw : c w ≠ 0) : (Λ w Y).re ≤ 0 := by
  classical
  by_contra! hpos
  let r := (Λ w Y).re
  let f (a : W → ℂ) (t : ℝ) := (Real.exp (-r * t) : ℂ) *
    ∑ k, a k * (c k * Complex.exp (Λ k (t • Y)))
  have hspan : Submodule.span ℂ (Set.range fun x : U => fun k => Complex.exp (Λ k x)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr (linearIndependent_exp_wall Λ hinj hU hne)
  have hlim (a : W → ℂ) : Tendsto (f a) atTop (𝓝 0) := by
    have ha : a ∈ Submodule.span ℂ (Set.range fun x : U => fun k => Complex.exp (Λ k x)) := by
      rw [hspan]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨C, n, hb⟩ := hgrowth x x.property
      have ht : Tendsto (fun t : ℝ => Real.exp (-r * t) * (C * t ^ n)) atTop (𝓝 0) := by
        simpa [r, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (Λ w Y).re hpos).const_mul C
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
      filter_upwards [hb] with t h
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      simpa only [map_add, Complex.exp_add, mul_left_comm, mul_assoc] using h
    | zero => simp [f]
    | add a b _ _ ha hb => simpa [f, add_mul, Finset.sum_add_distrib, mul_add] using ha.add hb
    | smul z a _ ha =>
      simpa [f, mul_assoc, mul_left_comm, Finset.mul_sum] using ha.const_mul z
  have he (t : ℝ) : ‖f (Pi.single w 1) t‖ = ‖c w‖ := by
    simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp, map_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rw [mul_left_comm, ← Real.exp_add, show -r * t + t * (Λ w Y).re = 0 by unfold r; ring,
      Real.exp_zero, mul_one]
  have hzero := (hlim (Pi.single w 1)).norm
  simp only [he, norm_zero] at hzero
  exact hw (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hzero))

end

section

variable {W E V ι : Type*} [Fintype W] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The induction step from adjacent Cartans. On each wall the normal
derivative of the seed expansion agrees with that for coefficients `d i`
from the adjacent Cartan. Their translated rates are nonpositive along the
wall by the induction hypothesis `hadj`. -/
theorem translatedCartanRate_nonpos_of_normalDerivatives
    (α : ι → E →ₗ[ℝ] ℝ) (N : ι → E) (s : ι → W → W)
    (seed target : W → E →ₗ[ℝ] ℝ) (c : W → ℂ)
    (geom : CartanChamberTranslation α N s seed target)
    (L : E →ₗ[ℝ] V) (Λ : W → V →ₗ[ℝ] ℂ) (hinj : Function.Injective Λ)
    (hseed : ∀ w X, seed w X = (Λ w (L X)).re)
    (hgrowth : ∀ Y, (∀ i, 0 ≤ α i Y) → ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
        ‖∑ k, c k * Complex.exp (Λ k (x + t • L Y))‖ ≤ C * t ^ n)
    (A : ι → Type*) [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
    (weight : ∀ i, W → A i →ₗ[ℝ] ℂ) (d : ι → W → ℂ)
    (hregular : ∀ i w, seed w (N i) ≠ 0)
    (hpair : ∀ i j k, weight i k = weight i j ↔ k = j ∨ k = s i j)
    (hboundary : ∀ i, ∃ U : Set (A i), IsOpen U ∧ U.Nonempty ∧
      Set.EqOn (schmidCartanNormalDerivative (fun w => seed w (N i)) (weight i) c)
        (schmidCartanNormalDerivative (fun w => seed w (N i)) (weight i) (d i)) U)
    (hadj : ∀ i w, d i w ≠ 0 → ∀ X, (∀ j, 0 ≤ α j X) → α i X = 0 → target w X ≤ 0)
    (w : W) (hw : c w ≠ 0) (Y : E) (hY : ∀ i, 0 ≤ α i Y) : target w Y ≤ 0 := by
  refine translatedCartanRate_nonpos_of_wall_matching α N s seed target c geom ?_ ?_ w hw Y hY
  · intro j hj X hX
    obtain ⟨U, hU, hne, hgr⟩ := hgrowth X hX
    rw [hseed]
    exact cartanRate_nonpos_of_ray_growth Λ hinj c hU hne (L X) hgr j hj
  · intro i j X hX hi hpos
    obtain ⟨U, hU, hne, he⟩ := hboundary i
    have href (k : W) : seed (s i k) (N i) = -seed k (N i) := by
      rw [geom.hs, geom.hn]; ring
    have hdiff := schmidCartanWall_coeff_sub_reflected_eq_of_deriv
      (fun k => seed k (N i)) (weight i) c (d i) (s i) href (hregular i) (hpair i) hU hne he j
    have hz (k : W) (hk : 0 < target k X) : d i k = 0 := by
      by_contra h
      exact hk.not_ge (hadj i k h X hX hi)
    rw [hz j hpos, hz (s i j) (by simpa [geom.ht, hi] using hpos), sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff

end

end Langlands.RealReductive
