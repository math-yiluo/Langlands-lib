import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative
import Langlands.Representation.RealReductive.SmoothInductionModerateGrowth
import Langlands.Representation.Archimedean.CoverSchwartzLeftTranslation

/-! # Polynomial growth of derivatives of Iwasawa exponentials -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Metric Multiplicative
open private scalarRep exists_spherical from Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
open private differentiableAt_of_cexp_zero from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

local notation "γ" => R.coverOneParameter (MonoidHom.id G)

section Words

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem rightWord_translate (w : List ↥R.lieAlgebra) (f : G → V) (g k : G) :
    iteratedRightDerivative γ w (fun h => f (g * h)) k = iteratedRightDerivative γ w f (g * k) := by
  induction w generalizing k with
  | nil => rfl
  | cons X w ih => simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, mul_assoc]

private theorem word_append (w : List ↥R.lieAlgebra) (X : R.lieAlgebra) (f : G → V) :
    iteratedRightDerivative γ (w ++ [X]) f =
      iteratedRightDerivative γ w (iteratedRightDerivative γ [X] f) := by
  induction w with
  | nil => rfl
  | cons Y w ih => simp only [List.cons_append, iteratedRightDerivative, ih]

private theorem word_continuous {f : G → V} (h : IsSmoothAlong γ f) (w : List ↥R.lieAlgebra) :
    Continuous (iteratedRightDerivative γ w f) := by
  obtain ⟨D, h₀, hc, hd⟩ := h
  rw [iteratedRightDerivative_eq_witness γ D h₀ hd]
  exact hc w

private theorem word_one_smooth {f : G → V} (h : IsSmoothAlong γ f) (X : R.lieAlgebra) :
    IsSmoothAlong γ (iteratedRightDerivative γ [X] f) := by
  obtain ⟨D, h₀, hc, hd⟩ := h
  exact ⟨fun w => D (w ++ [X]), (iteratedRightDerivative_eq_witness γ D h₀ hd [X]).symm,
    fun w => hc _, fun Y w => hd Y _⟩

end Words

/-- Moderate growth at a fixed induction parameter, read as estimates of all
right words on the group. The exponent is independent of the section. -/
theorem rightWord_growth {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    (hu : σ.IsUnitary) (x : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    ∃ m : ℕ, ∀ F : P.normalizedInductionSmooth σ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
      ‖iteratedRightDerivative γ w F.val g‖ ≤ R.algebraicScale g ^ m * C := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let r := (normSeminorm ℂ C(R.maximalCompact, σ.Space)).comp (P.smoothInductionWord σ x w)
  obtain ⟨m, q, _, h⟩ := P.hasModerateGrowth_smoothInductionFrechet σ x hu r
    (P.continuous_smoothInductionWord σ x w).norm
  refine ⟨m, fun F => ⟨q F, apply_nonneg _ _, fun g => ?_⟩⟩
  have h₁ := (P.smoothInductionWord σ x w (Ind P σ x g⁻¹ F)).norm_coe_le_norm 1
  have h₂ : R.algebraicScale g⁻¹ = R.algebraicScale g := coverAlgebraicScale_inv R (MonoidHom.id G) g
  have h₃ := h₁.trans (h g⁻¹ F)
  change ‖iteratedRightDerivative γ w (fun k => F.val (g⁻¹⁻¹ * k)) 1‖ ≤ _ at h₃
  rwa [inv_inv, rightWord_translate, mul_one, h₂] at h₃

/-- A scalar family entire on fixed arguments, jointly continuous and bounded
on the radius two disk by a polynomial in the algebraic scale. -/
structure ModerateScalar (R : RealReductiveGroup 𝔸 G) (f : ℂ → G → ℂ) : Prop where
  cont : Continuous (Function.uncurry f)
  diff : ∀ g, Differentiable ℂ (fun z => f z g)
  bound : ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ∀ z ∈ ball (0 : ℂ) 2,
    ‖f z g‖ ≤ R.algebraicScale g ^ m * C

namespace ModerateScalar

variable {f t : ℂ → G → ℂ}

theorem mul (h : ModerateScalar R f) (h' : ModerateScalar R t) :
    ModerateScalar R (fun z g => f z g * t z g) := by
  refine ⟨h.cont.mul h'.cont, fun g => (h.diff g).mul (h'.diff g), ?_⟩
  obtain ⟨m, C, hC, hb⟩ := h.bound
  obtain ⟨n, D, hD, hd⟩ := h'.bound
  refine ⟨m+n, C*D, mul_nonneg hC hD, fun g z hz => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hb g z hz) (hd g z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb g z hz))

theorem add (h : ModerateScalar R f) (h' : ModerateScalar R t) :
    ModerateScalar R (fun z g => f z g + t z g) := by
  refine ⟨h.cont.add h'.cont, fun g => (h.diff g).add (h'.diff g), ?_⟩
  obtain ⟨m, C, hC, hb⟩ := h.bound
  obtain ⟨n, D, hD, hd⟩ := h'.bound
  refine ⟨max m n, C+D, add_nonneg hC hD, fun g z hz => ?_⟩
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add ((hb g z hz).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (R.one_le_algebraicScale _) (le_max_left _ _)) hC))
    ((hd g z hz).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (R.one_le_algebraicScale _) (le_max_right _ _)) hD)))

private theorem sum {ι : Type*} (s : List ι) (f : ι → ℂ → G → ℂ)
    (h : ∀ i ∈ s, ModerateScalar R (f i)) :
    ModerateScalar R (fun z g => (s.map fun i => f i z g).sum) := by
  induction s with
  | nil => exact ⟨continuous_const, fun _ => differentiable_const 0,
      0, 0, le_rfl, fun _ _ _ => by simp⟩
  | cons i s ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem fixed (d : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    ModerateScalar R (fun _ => iteratedRightDerivative γ w (fun g => Complex.exp (d (P.iwasawaHeight g)))) := by
  refine ⟨(word_continuous (smooth_height_exp d) w).comp continuous_snd,
    fun _ => differentiable_const _, ?_⟩
  let x := -d - ParabolicPair.ComplexDual.ofReal (P := P) P.rho
  obtain ⟨F, hF⟩ := exists_spherical x
  have he : (fun g => Complex.exp (d (P.iwasawaHeight g))) = F.val := by
    funext g
    obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
    rw [P.iwasawaHeight_eq (k := k) (s := s) rfl,
      P.apply_mul_inducing_of_mem_normalizedInductionSmooth (scalarRep P) x F.property, hF,
      P.inducingRep_apply, map_inv, P.splitCoord_inv]
    let X := P.splitCoord (P.inducingLevi s)
    change Complex.exp (d X) = Complex.exp (x (-X) + (P.rho (-X) : ℂ)) * 1
    rw [mul_one, map_neg, map_neg, Complex.ofReal_neg]
    change Complex.exp (d X) = Complex.exp (-(-d X - (P.rho X : ℂ)) + -(P.rho X : ℂ))
    congr 1
    ring
  have hu : (scalarRep P).IsUnitary := fun _ _ _ => rfl
  obtain ⟨m, hm⟩ := rightWord_growth hu x w
  obtain ⟨C, hC, hb⟩ := hm F
  rw [he]
  exact ⟨m, C, hC, fun g _ _ => hb g⟩

private theorem height (d : P.ComplexDual) :
    ModerateScalar R (fun z g => Complex.exp (z * d (P.iwasawaHeight g))) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hd : Continuous (fun g => d (P.iwasawaHeight g)) :=
    (show P.splitPart →ₗ[ℝ] ℂ from d).continuous_of_finiteDimensional.comp P.continuous_iwasawaHeight
  refine ⟨(continuous_fst.mul (hd.comp continuous_snd)).cexp,
    fun _ => (differentiable_id.mul_const _).cexp, ?_⟩
  let a : P.ComplexDual := ParabolicPair.ComplexDual.ofReal (P := P) (2 • Complex.reLm.comp d)
  let b : P.ComplexDual := ParabolicPair.ComplexDual.ofReal (P := P) (2 • Complex.imLm.comp d)
  have h := ((fixed a []).add (fixed (-a) [])).mul ((fixed b []).add (fixed (-b) []))
  obtain ⟨m, C, hC, hb⟩ := h.bound
  refine ⟨m, C, hC, fun g z hz => le_trans ?_ (hb g z hz)⟩
  let u := d (P.iwasawaHeight g)
  have he (r : ℝ) : Real.exp (2 * |r|) ≤ ‖Complex.exp (↑(2*r)) + Complex.exp (-↑(2*r))‖ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hr, mul_neg]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hz' : ‖z‖ ≤ 2 := le_of_lt (by simpa [mem_ball] using hz)
  have h₁ : (z*u).re ≤ 2 * |u.re| + 2 * |u.im| := by
    rw [Complex.mul_re]
    have h₁ := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz') (abs_nonneg u.re)
    have h₂ := mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz') (abs_nonneg u.im)
    rw [← abs_mul] at h₁ h₂
    exact sub_eq_add_neg (z.re*u.re) (z.im*u.im) ▸ add_le_add ((le_abs_self _).trans h₁)
      ((neg_le_abs _).trans h₂)
  rw [Complex.norm_exp, norm_mul]
  refine (Real.exp_le_exp.mpr h₁).trans ?_
  rw [Real.exp_add]
  have ha : a (P.iwasawaHeight g) = ↑(2 * u.re) := by
    change ((2 • u.re : ℝ) : ℂ) = _
    rw [two_smul, two_mul]
  have hb' : b (P.iwasawaHeight g) = ↑(2 * u.im) := by
    change ((2 • u.im : ℝ) : ℂ) = _
    rw [two_smul, two_mul]
  have neg (c : P.ComplexDual) (Y : P.splitPart) : (-c) Y = -c Y := rfl
  simp only [iteratedRightDerivative, neg, ha, hb']
  exact mul_le_mul (he _) (he _) (Real.exp_pos _).le (norm_nonneg _)

private theorem word_length {ι : Type*} (w : List ι) (p : List ι × List ι)
    (h : p ∈ productDerivativeWords w) : p.1.length ≤ w.length := by
  induction w generalizing p with
  | nil => simp [productDerivativeWords] at h; simp [h]
  | cons i w ih =>
    rw [productDerivativeWords, List.mem_flatMap] at h
    obtain ⟨q, hq, h⟩ := h
    have := ih q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [List.length_cons] <;> omega

private theorem product_word (hf : ∀ z, IsSmoothAlong γ (f z))
    (ht : ∀ z, IsSmoothAlong γ (t z)) (w : List ↥R.lieAlgebra)
    (h : ∀ u : List ↥R.lieAlgebra, u.length ≤ w.length →
      ModerateScalar R (fun z => iteratedRightDerivative γ u (f z)))
    (h' : ∀ u, ModerateScalar R (fun z => iteratedRightDerivative γ u (t z))) :
    ModerateScalar R (fun z => iteratedRightDerivative γ w (fun g => f z g • t z g)) := by
  have e : (fun z => iteratedRightDerivative γ w (fun g => f z g • t z g)) =
      fun z g => ((productDerivativeWords w).map fun p =>
        iteratedRightDerivative γ p.1 (f z) g * iteratedRightDerivative γ p.2 (t z) g).sum := by
    funext z g
    exact (hf z).iteratedRightDerivative_smul (ht z) w g
  rw [e]
  exact sum _ (fun p z g => iteratedRightDerivative γ p.1 (f z) g *
    iteratedRightDerivative γ p.2 (t z) g) (fun p hp => (h _ (word_length w p hp)).mul (h' _))

private theorem first_height (d : P.ComplexDual) (X : R.lieAlgebra) (z : ℂ) :
    iteratedRightDerivative γ [X] (fun g => Complex.exp (z * d (P.iwasawaHeight g))) =
      fun g => Complex.exp (z * d (P.iwasawaHeight g)) •
        (z • (Complex.exp ((-d) (P.iwasawaHeight g)) •
          iteratedRightDerivative γ [X] (fun a => Complex.exp (d (P.iwasawaHeight a))) g)) := by
  funext g
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let r := fun t : ℝ => d (P.iwasawaHeight (g * γ X (ofAdd t)))
  have hc : Continuous r := by
    have hγ : Continuous (fun t : ℝ => γ X (ofAdd t)) := by
      simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
      exact R.continuous_exp.comp (continuous_id.smul continuous_const)
    exact (show P.splitPart →ₗ[ℝ] ℂ from d).continuous_of_finiteDimensional.comp
      (P.continuous_iwasawaHeight.comp (continuous_const.mul hγ))
  have hd : DifferentiableAt ℝ (fun t => Complex.exp (r t)) 0 := by
    obtain ⟨D, h₀, _, hD⟩ := smooth_height_exp d
    have h := (hD X [] g).differentiableAt
    rw [h₀] at h
    exact h
  have hd' : DifferentiableAt ℝ (fun t => r t - r 0) 0 := by
    refine differentiableAt_of_cexp_zero (hc.continuousAt.sub continuousAt_const) (sub_self _) ?_
    simp only [Complex.exp_sub]
    exact hd.div_const _
  have hr : DifferentiableAt ℝ r 0 := by
    simpa only [sub_add_cancel] using hd'.add_const (r 0)
  have h₀ : r 0 = d (P.iwasawaHeight g) := by
    simp only [r, show γ X (ofAdd 0) = 1 from map_one _, mul_one]
  change deriv (fun t => Complex.exp (z * r t)) 0 =
    Complex.exp (z * d (P.iwasawaHeight g)) * (z * (Complex.exp (-d (P.iwasawaHeight g)) *
      deriv (fun t => Complex.exp (r t)) 0))
  rw [(hr.hasDerivAt.const_mul z).cexp.deriv, hr.hasDerivAt.cexp.deriv, h₀,
    ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]

private theorem z_smul_word {a : G → ℂ} (ha : IsSmoothAlong γ a) (w : List ↥R.lieAlgebra)
    (h : ModerateScalar R (fun _ => iteratedRightDerivative γ w a)) :
    ModerateScalar R (fun z => iteratedRightDerivative γ w (z • a)) := by
  have he (z : ℂ) : iteratedRightDerivative γ w (z • a) =
      fun g => z * iteratedRightDerivative γ w a g := by
    obtain ⟨D, h₀, _, hd⟩ := ha
    rw [iteratedRightDerivative_eq_witness γ D h₀ hd]
    exact iteratedRightDerivative_eq_witness γ (fun v => z • D v) (by rw [h₀])
      (fun i v g => (hd i v g).const_smul z) w
  simp only [he]
  have hz : ModerateScalar R (fun z _ => z) := by
    refine ⟨continuous_fst, fun _ => differentiable_id, 0, 2, by norm_num, fun g z hz => ?_⟩
    simpa only [pow_zero, one_mul] using (show ‖z‖ < 2 by simpa [mem_ball] using hz).le
  exact hz.mul h

theorem height_word (d : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    ModerateScalar R (fun z => iteratedRightDerivative γ w
      (fun g => Complex.exp (z * d (P.iwasawaHeight g)))) := by
  suffices ∀ n : ℕ, ∀ w : List ↥R.lieAlgebra, w.length ≤ n →
      ModerateScalar R (fun z => iteratedRightDerivative γ w
        (fun g => Complex.exp (z * d (P.iwasawaHeight g)))) from this _ w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)]
    exact height d
  | succ n ih =>
    intro w hw
    induction w using List.reverseRecOn with
    | nil => exact height d
    | append_singleton w X _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] at hw
      simp only [word_append, first_height]
      let a := fun g => Complex.exp ((-d) (P.iwasawaHeight g)) •
        iteratedRightDerivative γ [X] (fun b => Complex.exp (d (P.iwasawaHeight b))) g
      have h₁ := smooth_height_exp (-d)
      have h₂ := word_one_smooth (smooth_height_exp d) X
      have ha : IsSmoothAlong γ a := h₁.smul h₂
      have hm (u) : ModerateScalar R (fun _ => iteratedRightDerivative γ u a) := by
        refine product_word (fun _ => h₁) (fun _ => h₂) u (fun v _ => fixed (-d) v) (fun v => ?_)
        simp only [← word_append]
        exact fixed d _
      exact product_word (f := fun z g => Complex.exp (z * d (P.iwasawaHeight g)))
        (t := fun z => z • a) (fun z => smooth_height_exp (z • d))
        (fun z => ha.const_smul z) w (fun u hu => ih u (hu.trans hw))
        (fun u => z_smul_word ha u (hm u))

end ModerateScalar

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
