import Langlands.Stabilization.Local.Schwartz.Vanishing
import Langlands.Stabilization.Local.ChamberInversionProof

/-! # Restriction of chamber sums and the inductive vanishing step

A direction of a chamber `P` of `R` and a direction of the chamber `P ∩ S` of a
symmetric subset `S ⊆ R` take the same sign on every restricted root of `S`.
So both select the same side of every pole on the coroot rays of `S`, and the
shifted Fourier coefficients on the two contours agree. Regrouping the chambers
by their intersection with `S` gives the restriction of chamber sums. The step
then splits the coefficients of `Θ = J - C - ∑ F_i` on a deep contour into the
three terms of the vanishing argument. -/

noncomputable section
open Classical MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Schwartz

open GMFamily Spectral Chamber

universe u v

section Signs

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R S : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}

private theorem restrictedRoot_neg (r : E) : restrictedRoot a (-r) = -restrictedRoot a r := by
  unfold restrictedRoot
  rw [map_neg]

/-- Let `Q` be a chamber of `S` containing every root of `S` that is positive for
the chamber `P` of `R`. A direction of `P` and a direction of `Q` have the same
sign on the restricted root of every element of `S` with nonzero restriction. -/
private theorem same_sign (h : S ⊆ R) (hS : ∀ r ∈ S, -r ∈ S) {P : parabolics R a}
    {Q : parabolics S a} (hPQ : ∀ r ∈ S, r ∈ P.val → r ∈ Q.val) {w w' : a →ₗ[ℝ] ℝ}
    (hw : Direction P w) (hw' : Direction Q w') {r : E} (hr : r ∈ S)
    (hne : restrictedRoot a r ≠ 0) :
    (0 < w (restrictedRoot a r) ∧ 0 < w' (restrictedRoot a r)) ∨
      (w (restrictedRoot a r) < 0 ∧ w' (restrictedRoot a r) < 0) := by
  obtain ⟨p, hp, hP⟩ := mem_parabolics_iff.mp P.property
  rcases (hp.2 r (h hr) hne).lt_or_gt with hn | hpos
  · have hmem : -r ∈ P.val := by
      rw [hP, mem_posSet, inner_neg_left]
      exact ⟨h (hS r hr), neg_pos.mpr hn⟩
    have h1 := hw.1 (-r) hmem
    have h2 := hw'.1 (-r) (hPQ (-r) (hS r hr) hmem)
    rw [restrictedRoot_neg, map_neg, neg_pos] at h1 h2
    exact Or.inr ⟨h1, h2⟩
  · have hmem : r ∈ P.val := by
      rw [hP, mem_posSet]
      exact ⟨h hr, hpos⟩
    exact Or.inl ⟨hw.1 r hmem, hw'.1 r (hPQ r hr hmem)⟩

/-- Under the hypotheses of `same_sign`, a shift that is deep for a direction of
`Q`, with respect to poles on the coroot rays of `S`, is deep for any direction
of `P`. -/
private theorem deepShift_transfer (h : S ⊆ R) (hS : ∀ r ∈ S, -r ∈ S) {P : parabolics R a}
    {Q : parabolics S a} (hPQ : ∀ r ∈ S, r ∈ P.val → r ∈ Q.val) {w w' : a →ₗ[ℝ] ℝ}
    (hw : Direction P w) (hw' : Direction Q w') {L : List (↥Λ × ℂ)}
    (hL : OnCorootRays (fun r : S => restrictedRoot a r) L) {ν : a →ₗ[ℝ] ℝ}
    (hd : DeepShift w' ν L) : DeepShift w ν L := by
  intro p hp
  obtain ⟨hp0, r, s, hs, he⟩ := hL p hp
  change (p.1 : a) = s • restrictedRoot a r at he
  have hne : restrictedRoot a (r : E) ≠ 0 := by
    intro hz
    exact hp0 (Subtype.ext (by rw [he, hz, smul_zero]; rfl))
  have hval (u : a →ₗ[ℝ] ℝ) : u p.1 = s * u (restrictedRoot a r) := by
    rw [he, map_smul, smul_eq_mul]
  rcases hd p hp with h0 | ⟨hpos, hlt⟩ | ⟨hneg, hgt⟩
  · exact Or.inl h0
  · rw [hval] at hpos
    rcases same_sign h hS hPQ hw hw' r.property hne with hs' | hs'
    · exact Or.inr (Or.inl ⟨by rw [hval]; exact mul_pos hs hs'.1, hlt⟩)
    · exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le hs'.2.le))
  · rw [hval] at hneg
    rcases same_sign h hS hPQ hw hw' r.property hne with hs' | hs'
    · exact absurd hneg (not_lt.mpr (mul_nonneg hs.le hs'.2.le))
    · exact Or.inr (Or.inr ⟨by rw [hval]; exact mul_neg_of_pos_of_neg hs hs'.1, hgt⟩)

end Signs

section Contour

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

private theorem monomial_continuous (ν : V →ₗ[ℝ] ℝ) (x : Λ) :
    Continuous (fun t => monomial x (contour ν t)) := by
  simp only [contour_monomial]
  exact continuous_const.mul (phase_continuous x)

private theorem regular_continuous (ν : V →ₗ[ℝ] ℝ) {g : Torus Λ → ℂ} (hg : g ∈ regular Λ) :
    Continuous (fun t => g (contour ν t)) := by
  induction hg using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    exact monomial_continuous ν x
  | algebraMap c => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

private theorem denominator_continuous (ν : V →ₗ[ℝ] ℝ) (L : List (↥Λ × ℂ)) :
    Continuous (fun t => denominator L (contour ν t)) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => exact ((monomial_continuous ν p.1).sub continuous_const).mul ih

/-- A function whose product with `denominator L` is regular is continuous along a
contour that avoids the zeros of the denominator. -/
private theorem continuous_of_poles {ν : V →ₗ[ℝ] ℝ} {L : List (↥Λ × ℂ)} {f : Torus Λ → ℂ}
    (hf : ∃ g ∈ regular Λ, ∀ t, denominator L t ≠ 0 → f t * denominator L t = g t)
    (hd : ∀ t, denominator L (contour ν t) ≠ 0) :
    Continuous (fun t => f (contour ν t)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  have he (t : RealTorus Λ) : f (contour ν t) =
      g (contour ν t) / denominator L (contour ν t) :=
    (eq_div_iff (hd t)).mpr (hfg _ (hd t))
  simp only [he]
  exact (regular_continuous ν hg).div (denominator_continuous ν L) hd

private theorem shifted_integrable (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]
    [CompactSpace (RealTorus Λ)] {ν : V →ₗ[ℝ] ℝ} {f : Torus Λ → ℂ} (x : Λ)
    (hf : Continuous (fun t => f (contour ν t))) :
    Integrable (fun t => f (contour ν t) * monomial (-x) (contour ν t)) σ :=
  (hf.mul (monomial_continuous ν (-x))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Contour

/-- The restriction of chamber sums to the chambers of a symmetric subset. -/
theorem chamberRestriction : ChamberRestrictionStatement.{u} := by
  intro E _ _ _ R S a h hS Λ hΛ σ _ _ ω L f w ν w' ν' hL hf hd hd'
  obtain ⟨g, hg, hfg⟩ := hf
  have hPQ (P : parabolics R a) : ∀ r ∈ S, r ∈ P.val → r ∈ (restrictChamber h P).val :=
    fun r hr hrP => Finset.mem_inter.mpr ⟨hrP, hr⟩
  have key (P : parabolics R a) :
      shifted σ (ν P) f = shifted σ (ν' (restrictChamber h P)) f := by
    have hd'' : DeepShift (w P) (ν' (restrictChamber h P)) L :=
      deepShift_transfer h hS (hPQ P) (hd P).1 (hd' _).1 hL (hd' _).2
    exact ((shiftedCoefficient Λ hΛ σ (w P) (ν P) _ L (hd P).2 hd'').2.1 f g hg hfg).1
  funext x
  simp only [chamberCoefficient, restrictWeights, key, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- The inductive step of the vanishing proposition. -/
theorem vanishingStep : VanishingStepStatement.{u, v} := by
  intro E _ _ _ R a hR Λ hΛ σ _ _ ω L ι _ S hS L' J C Θ F w₀ ν₀ hω hL hJ hF hd₀ hfin hC hΘ
    hvan w ν hd
  have := hΛ.compact
  funext x
  set c : Λ → ℂ := fun y => chamberCoefficient σ ω ν₀ J y with hc_def
  set T := hfin.toFinset with hT
  have hCsum (z : Torus Λ) : C z = ∑ y ∈ T, c y * monomial y z := by
    rw [hC z]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro y hy
    rw [Set.Finite.coe_toFinset]
    exact left_ne_zero_of_mul hy
  have hcT : (if x ∈ T then c x else 0) = c x := by
    split_ifs with hx
    · rfl
    · rw [hT, Set.Finite.mem_toFinset] at hx
      exact (not_not.mp hx).symm
  -- The deep contours for `L` are deep for every sublist `L' i`.
  have hdi (i : ι) : IsDeep w ν (L' i) :=
    fun P => ⟨(hd P).1, fun p hp => (hd P).2 p ((hF i).2.1 p hp)⟩
  -- Splitting the coefficients of `Θ` on each deep contour.
  have hsplit (P : parabolics R a) : shifted σ (ν P) Θ x =
      shifted σ (ν P) J x - c x - ∑ i, shifted σ (ν P) (F i) x := by
    have hne := (shiftedCoefficient Λ hΛ σ (w P) (ν P) (ν P) L (hd P).2 (hd P).2).1
    have cJ := continuous_of_poles hJ hne
    have cF (i : ι) : Continuous (fun t => F i (contour (ν P) t)) :=
      continuous_of_poles (hF i).2.2.2
        (shiftedCoefficient Λ hΛ σ (w P) (ν P) (ν P) (L' i) ((hdi i) P).2 ((hdi i) P).2).1
    have cC : Continuous (fun t => C (contour (ν P) t)) := by
      simp only [hCsum]
      exact continuous_finsetSum _ fun y _ =>
        continuous_const.mul (monomial_continuous (ν P) y)
    have hCx : shifted σ (ν P) C x = c x := by
      have hint (y : Λ) := shifted_integrable σ x (monomial_continuous (ν P) y)
      have e1 : shifted σ (ν P) C x = ∑ y ∈ T, c y * shifted σ (ν P) (monomial y) x := by
        unfold shifted
        simp only [hCsum, Finset.sum_mul, mul_assoc]
        rw [integral_finsetSum _ fun y _ => (hint y).const_mul (c y)]
        simp only [integral_const_mul]
      rw [e1]
      simp only [shifted_monomial σ hΛ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      exact hcT
    rw [← hCx]
    unfold shifted
    have iJ := shifted_integrable σ x cJ
    have iC := shifted_integrable σ x cC
    have iF (i : ι) := shifted_integrable σ x (cF i)
    have e : (fun t => Θ (contour (ν P) t) * monomial (-x) (contour (ν P) t)) =
        fun t => (J (contour (ν P) t) * monomial (-x) (contour (ν P) t) -
          C (contour (ν P) t) * monomial (-x) (contour (ν P) t)) -
          ∑ i, F i (contour (ν P) t) * monomial (-x) (contour (ν P) t) := by
      funext t
      rw [hΘ _ (hne t), sub_mul, sub_mul, Finset.sum_mul]
    have iJC : Integrable (fun t => J (contour (ν P) t) * monomial (-x) (contour (ν P) t) -
        C (contour (ν P) t) * monomial (-x) (contour (ν P) t)) σ := iJ.sub iC
    rw [e, integral_sub iJC (integrable_finsetSum _ fun i _ => iF i),
      integral_sub iJ iC, integral_finsetSum _ fun i _ => iF i]
  -- (a) The chamber sum of `J` does not depend on the deep family.
  have hJx : ∑ P, (ω P x : ℂ) * shifted σ (ν P) J x = c x := by
    obtain ⟨g, hg, hJg⟩ := hJ
    refine Finset.sum_congr rfl fun P _ => ?_
    have hd' : DeepShift (w P) (ν₀ P) L :=
      deepShift_transfer (subset_refl R) hR (fun r _ hr => hr) (hd P).1 (hd₀ P).1 hL (hd₀ P).2
    rw [((shiftedCoefficient Λ hΛ σ (w P) (ν P) (ν₀ P) L (hd P).2 hd').2.1 J g hg hJg).1]
  -- (b) The weights sum to one.
  have htot : ∑ P, (ω P x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hω.total x, Complex.ofReal_one]
  -- (c) The chamber sums of each `F i` vanish.
  have hFx (i : ι) : ∑ P, (ω P x : ℂ) * shifted σ (ν P) (F i) x = 0 := by
    obtain ⟨hsym, _, hLi, hFi⟩ := hF i
    have hCI := chamberInversion (R := S i) a hsym
    choose w' hw' using hCI.1
    choose t ht using fun Q => ((hCI.2 (L' i) hLi).1 Q (w' Q) (hw' Q)).exists
    have hd' : IsDeep w' (fun Q => t Q • w' Q) (L' i) := fun Q => ⟨hw' Q, ht Q⟩
    have hres := chamberRestriction a (hS i) hsym hΛ σ ω (L' i) (F i) w ν w' _ hLi hFi
      (hdi i) hd'
    have := congrFun (hres.trans (hvan i w' _ hd')) x
    simpa only [chamberCoefficient, Pi.zero_apply] using this
  calc chamberCoefficient σ ω ν Θ x
      = (∑ P, (ω P x : ℂ) * shifted σ (ν P) J x) - (∑ P, (ω P x : ℂ)) * c x -
          ∑ i, ∑ P, (ω P x : ℂ) * shifted σ (ν P) (F i) x := by
        simp only [chamberCoefficient, hsplit, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    _ = 0 := by rw [hJx, htot, Finset.sum_eq_zero fun i _ => hFx i]; ring

/-- The restriction of chamber sums and the inductive step of the vanishing
proposition of Mœglin–Waldspurger VIII.1.8. -/
theorem vanishing : VanishingStatement.{u, v} :=
  ⟨chamberRestriction, vanishingStep⟩

end Langlands.Stabilization.Local.Schwartz
