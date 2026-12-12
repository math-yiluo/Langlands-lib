import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable

/-! # Pointwise spherical estimates from a weighted integral -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace XiLocalization

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  (μ : Measure H) [IsHaarMeasure μ] [IsMulRightInvariant μ]

omit [SecondCountableTopology H] in
/-- A nonnegative function comparable under left translations near the identity
is controlled by its integrals against right translates of a positive kernel. -/
theorem localize (F : H → ℝ≥0∞) (W : H → ℝ) (hw : Continuous W) (hp : 0 < W 1)
    (hc : ∀ S : Set H, IsCompact S → ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ S, ∀ x, F x ≤ ENNReal.ofReal C * F (b * x)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ x, F x ≤ B * ∫⁻ z, F z * ENNReal.ofReal (W (z * x⁻¹)) ∂μ := by
  obtain ⟨S, ⟨hmem, hS⟩, hsub⟩ := compact_basis_nhds (1 : H) |>.mem_iff.mp
    (hw.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hp)))
  obtain ⟨C, hC, h⟩ := hc S hS
  let a := ENNReal.ofReal (W 1 / 2)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hp)).ne'
  have hm : μ S ≠ 0 := (measure_pos_of_mem_nhds μ hmem).ne'
  refine ⟨(a * μ S)⁻¹ * ENNReal.ofReal C, ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (mul_ne_zero ha hm)) ENNReal.ofReal_ne_top, fun x => ?_⟩
  let f (z : H) := F z * ENNReal.ofReal (W (z * x⁻¹))
  have he : F x * (a * μ S) ≤ ENNReal.ofReal C * ∫⁻ z, f z ∂μ := calc
    _ = ∫⁻ _ in S, F x * a ∂μ := by rw [setLIntegral_const, mul_assoc]
    _ ≤ ∫⁻ b in S, ENNReal.ofReal C * f (b * x) ∂μ := by
      apply setLIntegral_mono' hS.measurableSet
      intro b hb
      dsimp only [f]
      rw [mul_inv_cancel_right, ← mul_assoc]
      exact mul_le_mul' (h b hb x) (ENNReal.ofReal_le_ofReal (le_of_lt (hsub hb)))
    _ ≤ ∫⁻ b, ENNReal.ofReal C * f (b * x) ∂μ := setLIntegral_le_lintegral _ _
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_right_eq_self]
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv (mul_ne_zero ha hm)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.measure_lt_top.ne), mul_comm]
  exact he

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

/-- The product formula turns a finite spherical moment into a pointwise bound. -/
theorem spherical (d : R.IwasawaCoordinates) (π : H →* G) (hπ : Continuous π)
    (F : H → ℝ≥0∞) (hf : Measurable F)
    (hk : ∀ k : K, ∃ b : H, π b = k ∧ ∀ x, F (x * b) = F x)
    (hc : ∀ S : Set H, IsCompact S → ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ S, ∀ x, F x ≤ ENNReal.ofReal C * F (b * x))
    (hi : (∫⁻ z, F z * ENNReal.ofReal (sphericalXi d (π z)) ∂μ) ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, F x ≤ ENNReal.ofReal (C * sphericalXi d (π x)) := by
  let W := sphericalXi d ∘ π
  obtain ⟨B,hB,h⟩ := localize μ F W ((continuous_sphericalXi d).comp hπ) (sphericalXi_pos d _) hc
  let I := ∫⁻ z, F z * ENNReal.ofReal (W z) ∂μ
  change I ≠ ⊤ at hi
  refine ⟨(B * I).toReal, ENNReal.toReal_nonneg, fun x => (h x).trans ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hB hi),
    mul_assoc]
  apply mul_le_mul_right
  let y := (π x)⁻¹
  let J (z : H) (k : K) := F z * ENNReal.ofReal (sphericalXi d (π z * (k : G) * y))
  have hJ : Measurable (Function.uncurry J) :=
    (hf.comp measurable_fst).mul (((continuous_sphericalXi d).comp
      (((hπ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul_const y)).measurable.ennreal_ofReal)
  have h1 (k : K) : (∫⁻ z, F z * ENNReal.ofReal (W (z * x⁻¹)) ∂μ) = ∫⁻ z, J z k ∂μ := by
    obtain ⟨b,hb,hf'⟩ := hk k
    rw [← lintegral_mul_right_eq_self (μ := μ) (fun z => F z * ENNReal.ofReal (W (z * x⁻¹))) b]
    simp only [hf', W, Function.comp_apply, map_mul, map_inv, hb, J, y]
  have h2 (z : H) : (∫⁻ k, J z k ∂dk) = F z * ENNReal.ofReal (W z) * ENNReal.ofReal (sphericalXi d (π x)) := by
    have ht : Continuous (fun k : K => sphericalXi d (π z * (k : G) * y)) :=
      (continuous_sphericalXi d).comp ((continuous_const.mul continuous_subtype_val).mul_const y)
    have ht' := ht.integrable_of_hasCompactSupport (μ := dk) (HasCompactSupport.of_compactSpace _)
    dsimp only [J]
    rw [lintegral_const_mul _ ht.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal ht' (ae_of_all _ fun _ => (sphericalXi_pos d _).le),
      integral_sphericalXi_mul_compact_mul, ENNReal.ofReal_mul (sphericalXi_pos d _).le,
      show sphericalXi d y = sphericalXi d (π x) from sphericalXi_inv d _, mul_assoc]
    rfl
  calc
    _ = ∫⁻ k, ∫⁻ z, J z k ∂μ ∂dk := by simp_rw [← h1]; simp
    _ = ∫⁻ z, ∫⁻ k, J z k ∂dk ∂μ := (lintegral_lintegral_swap hJ.aemeasurable).symm
    _ = _ := by simp_rw [h2]; rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

    _ ≤ _ := le_rfl

def weight (d : R.IwasawaCoordinates) (s : ℝ) (g : G) : ℝ :=
  sphericalXi d g * (1 + R.cartanLength g) ^ (-s)

variable (d : R.IwasawaCoordinates) (s : ℝ)

theorem base_pos (g : G) : 0 < 1 + R.cartanLength g :=
  add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)

theorem weight_pos (g : G) : 0 < weight d s g :=
  mul_pos (sphericalXi_pos d g) (Real.rpow_pos_of_pos (base_pos (R := R) g) _)

theorem weight_cont : Continuous (weight d s) :=
  (continuous_sphericalXi d).mul ((continuous_const.add R.continuous_cartanLength_of_traceForm).rpow_const
    (fun g => Or.inl (base_pos (R := R) g).ne'))

theorem length_right (g : G) (k : K) : R.cartanLength (g * (k : G)) = R.cartanLength g := by
  obtain ⟨e,he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨j,X⟩, rfl⟩ := e.surjective g
  rw [he, cartanMap_apply, R.cartanLength_mul_exp_mul]
  simpa using (R.cartanLength_mul_exp_mul j 1 X).symm

theorem length_inv (g : G) : R.cartanLength g⁻¹ = R.cartanLength g := by
  obtain ⟨e,he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨j,X⟩, rfl⟩ := e.surjective g
  rw [he, R.cartanLength_cartanMap, cartanMap_apply, mul_inv_rev, ← R.exp_neg,
    ← Subgroup.coe_inv, length_right]
  rw [show R.exp (-(X : R.lieAlgebra)) = R.cartanMap (1,-X) by simp, R.cartanLength_cartanMap]
  simp [R.dagger.linear.map_neg]

theorem weight_inv (g : G) : weight d s g⁻¹ = weight d s g := by
  rw [weight, length_inv, sphericalXi_inv, weight]

theorem weight_right (g : G) (k : K) : weight d s (g * (k : G)) = weight d s g := by
  rw [weight, length_right, sphericalXi_mul_compact, weight]

theorem weight_left (k : K) (g : G) : weight d s ((k : G) * g) = weight d s g := by
  rw [← weight_inv, mul_inv_rev, ← Subgroup.coe_inv, weight_right, weight_inv]

open private exists_cartanLength_succ_translate_le exists_iwasawaLogModulus_bound from
  Langlands.Representation.RealReductive.SphericalXiWeightTranslation

theorem weight_compare (hs : 0 ≤ s) {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ S, ∀ g, weight d s g ≤ C * weight d s (b * g) := by
  obtain ⟨D,hD,h⟩ := exists_cartanLength_succ_translate_le (R := R) hS (isCompact_singleton (x := (1 : G)))
  obtain ⟨B, -, hB⟩ := exists_iwasawaLogModulus_bound d hS.inv
  have hd := zero_lt_one.trans_le hD
  refine ⟨Real.exp B * D ^ s, mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hd _), fun b hb g => ?_⟩
  have t := (abs_le.mp ((d.abs_log_sphericalXi_mul_sub_le g⁻¹ b⁻¹).trans
    (hB b⁻¹ (inv_mem_inv.mpr hb)))).1
  rw [← mul_inv_rev, sphericalXi_inv, sphericalXi_inv] at t
  have hx : sphericalXi d g ≤ Real.exp B * sphericalXi d (b * g) := by
    have he := Real.exp_le_exp.mpr (show Real.log (sphericalXi d g) ≤ B + Real.log (sphericalXi d (b * g)) by linarith)
    rwa [Real.exp_log (sphericalXi_pos d _), Real.exp_add, Real.exp_log (sphericalXi_pos d _)] at he
  have ht := h hb (mem_singleton (1 : G)) g
  rw [mul_one] at ht
  have hl := Real.rpow_le_rpow_of_nonpos (base_pos (R := R) _) ht (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hd.le (base_pos (R := R) _).le, Real.rpow_neg hd.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd s)] at hl
  unfold weight
  rw [mul_mul_mul_comm (Real.exp B)]
  exact mul_le_mul hx hl (Real.rpow_nonneg (base_pos (R := R) _).le _) (mul_pos (Real.exp_pos _) (sphericalXi_pos d _)).le

/-- The diagonal square estimates give mixed integrals without comparing coordinates. -/
theorem mixed {X : Type*} [MeasurableSpace X] (ν : Measure X) {f g l : X → ℝ}
    (hp : ∀ x, 0 ≤ l x) (hi : Integrable (fun x => f x ^ 2 * l x) ν)
    (hj : Integrable (fun x => g x ^ 2 * l x) ν) :
    (∫⁻ x, ENNReal.ofReal (f x * l x * g x) ∂ν) ≠ ⊤ := by
  have h := hi.add hj
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h.hasFiniteIntegral
  rw [Real.enorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (le_abs_self _)
  change f x * l x * g x ≤ f x ^ 2 * l x + g x ^ 2 * l x
  rw [← add_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]) (hp x)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The weighted integral is unchanged if the Iwasawa weight is averaged over
any compact family in the maximal compact subgroup with a probability measure. -/
theorem average (D : R.IwasawaCoordinates) (ν : Measure R.zeroGroup) [IsHaarMeasure ν]
    {J : Type*} [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
    [SecondCountableTopology J] [CompactSpace J] (κ : Measure J) [IsProbabilityMeasure κ]
    (j : J → G) (hj : Continuous j) (hk : ∀ t, j t ∈ R.maximalCompact) :
    (∫⁻ x : R.zeroGroup, ENNReal.ofReal (weight d s x *
      ∫ t, D.iwasawaWeight (j t * x) ∂κ) ∂ν) =
    ∫⁻ x : R.zeroGroup, ENNReal.ofReal (weight d s x * D.iwasawaWeight x) ∂ν := by
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let f (x : R.zeroGroup) := ENNReal.ofReal (weight d s x * D.iwasawaWeight x)
  let F (x : R.zeroGroup) (t : J) := ENNReal.ofReal (weight d s x * D.iwasawaWeight (j t * x))
  have hF : Measurable (Function.uncurry F) :=
    (((weight_cont d s).comp (continuous_subtype_val.comp continuous_fst)).mul
      (D.continuous_iwasawaWeight.comp ((hj.comp continuous_snd).mul
        (continuous_subtype_val.comp continuous_fst)))).measurable.ennreal_ofReal
  have h1 (x : R.zeroGroup) : ENNReal.ofReal (weight d s x *
      ∫ t, D.iwasawaWeight (j t * x) ∂κ) = ∫⁻ t, F x t ∂κ := by
    have ht : Continuous (fun t => D.iwasawaWeight (j t * x)) := D.continuous_iwasawaWeight.comp (hj.mul_const (x : G))
    rw [ENNReal.ofReal_mul (weight_pos d s _).le, ofReal_integral_eq_lintegral_ofReal
      (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun _ => Real.exp_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [F, ENNReal.ofReal_mul (weight_pos d s _).le]
  have h2 (t : J) : (∫⁻ x, F x t ∂ν) = ∫⁻ x, f x ∂ν := by
    let b : R.zeroGroup := ⟨j t, R.maximalCompact_le_zeroGroup (hk t)⟩
    rw [← lintegral_mul_left_eq_self (μ := ν) f b]
    have hb (x : R.zeroGroup) : weight d s (↑(b * x) : G) = weight d s x :=
      weight_left d s ⟨j t,hk t⟩ x
    simp only [f, hb]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [h2]
  simp [f]

theorem finite_ambient (D : R.IwasawaCoordinates) (ν : Measure R.zeroGroup) [IsHaarMeasure ν] :
    ∃ t : ℝ, 0 ≤ t ∧ (∫⁻ x : R.zeroGroup,
      ENNReal.ofReal (weight d t x * D.iwasawaWeight x) ∂ν) ≠ ⊤ := by
  let := R.secondCountableTopology
  obtain ⟨a, ha⟩ := R.xiSquareWeightIntegrable d ν inferInstance
  obtain ⟨b, hb⟩ := R.xiSquareWeightIntegrable D ν inferInstance
  let t := max 0 (max a b)
  refine ⟨t, le_max_left .., ?_⟩
  rw [← average d t D ν dk (fun k : K => (k : G)) continuous_subtype_val (fun k => k.2)]
  exact mixed ν (f := fun x => sphericalXi d x) (g := fun x => sphericalXi D x)
    (l := fun x => (1 + R.cartanLength x) ^ (-t))
    (fun _ => Real.rpow_nonneg (base_pos (R := R) _).le _)
    (ha _ ((le_max_left ..).trans (le_max_right ..))) (hb _ ((le_max_right ..).trans (le_max_right ..)))

end XiLocalization
end Langlands.RealReductive
