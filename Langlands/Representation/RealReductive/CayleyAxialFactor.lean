import Langlands.Representation.RealReductive.CartanInvariantIntegralChange
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Mathlib.Analysis.Calculus.DSlope

/-! # Continuous division of signed Weyl denominators along root directions -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Classical
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G}
    {h : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (h →ₗ[ℝ] ℂ)}

open private cartanDenominatorFactor_ofReal_re from Langlands.Representation.RealReductive.CartanInvariantIntegralChange

private theorem signedFactor_sq (hh : R.IsThetaStableCartan h) (s : R.cartanSubgroup h)
    (β : h →ₗ[ℝ] ℂ) : signedCartanDenominatorFactor s β ^ 2 = cartanDenominatorFactor s β ^ 2 := by
  unfold signedCartanDenominatorFactor
  split
  next hb =>
    have he := cartanDenominatorFactor_ofReal_re hh s hb
    conv_lhs => rw [← he, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, he]
  next => rfl

/-- The signed denominator squared differs from the real discriminant by one sign per
positive root. This identity also holds on the walls. -/
theorem signedDenominator_sq (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    (x : R.rhoCover h P) :
    ((R.realRootSign h P x.val.1 : ℂ) * R.weylDenominator h P x) ^ 2 =
      (-1 : ℂ) ^ P.card * R.weylDiscriminant ((x.val.1 : R.zeroGroup) : G) := by
  have hz : (x.val.2 : ℂ) ^ 2 = ∏ β ∈ P, (R.cartanRootCharacter h β x.val.1 : ℂ) := by
    have he := congrArg (Units.coeHom ℂ) ((R.mem_rhoCover h).mp x.2)
    rw [rhoSquareCharacter_apply, map_prod] at he
    exact he
  rw [realRootSign_mul_weylDenominator hh, weylDiscriminant_eq_rootProduct hh hP,
    mul_pow, hz, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [signedFactor_sq hh, cartanDenominatorFactor, pow_two, ← mul_assoc, mul_sub (R.cartanRootCharacter h β x.val.1 : ℂ), mul_one,
    mul_inv_cancel₀ (R.cartanRootCharacter h β x.val.1).ne_zero, neg_one_mul, ← neg_sub, neg_mul]

private theorem signedFactor_ne_zero_iff (s : R.cartanSubgroup h) (β : h →ₗ[ℝ] ℂ) :
    signedCartanDenominatorFactor s β ≠ 0 ↔ (R.cartanRootCharacter h β s : ℂ) ≠ 1 := by
  unfold signedCartanDenominatorFactor cartanDenominatorFactor
  split <;> simp [sub_eq_zero, eq_comm (a := (1 : ℂ))]

theorem mem_rhoCoverRegularSet_of_signedDenominator_ne_zero (hh : R.IsThetaStableCartan h)
    (x : R.rhoCover h P) (hx : (R.realRootSign h P x.val.1 : ℂ) * R.weylDenominator h P x ≠ 0) :
    x ∈ R.rhoCoverRegularSet h P := by
  rw [realRootSign_mul_weylDenominator hh] at hx
  exact fun β hβ => (signedFactor_ne_zero_iff _ _).mp
    ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2) β hβ)

private theorem continuous_signedFactor (β : h →ₗ[ℝ] ℂ) :
    Continuous (fun s : R.cartanSubgroup h => signedCartanDenominatorFactor s β) := by
  have hc : Continuous (fun s : R.cartanSubgroup h => cartanDenominatorFactor s β) :=
    continuous_const.sub ((Units.continuous_val.comp (R.continuous_cartanRootCharacter h β)).inv₀
      (fun s => (R.cartanRootCharacter h β s).ne_zero))
  unfold signedCartanDenominatorFactor
  by_cases hb : R.IsRealCartanRoot h β
  · simp only [ite_eq_left hb]
    exact Complex.continuous_ofReal.comp hc.norm
  · simp only [ite_eq_right hb]
    exact hc

private theorem continuous_exp_slope : Continuous (dslope Complex.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_dslope_same.mpr (Complex.differentiable_exp _)
  exact (continuousAt_dslope_of_ne hz).mpr Complex.continuous_exp.continuousAt

private theorem exp_slope_factor (c : ℂ) (t : ℝ) :
    1 - (Complex.exp (t * c))⁻¹ = t * (c * dslope Complex.exp 0 (-(t * c))) := by
  have he := sub_smul_dslope Complex.exp 0 (-(t * c))
  rw [sub_zero, smul_eq_mul, neg_mul, Complex.exp_neg, Complex.exp_zero] at he
  rw [mul_assoc] at he
  exact (neg_inj.mp (he.trans (neg_sub _ _).symm)).symm

variable {E : Type*} [NormedAddCommGroup E]

/-- Divide the contribution of one singular root out of the signed denominator.
Real roots contribute an absolute value, and the remaining product is continuous. -/
theorem exists_signed_axial_factor (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    (x : R.rhoCover h P) (Z : E × ℝ → R.cartanZeroLieAlgebra h) (hZ : Continuous Z) (hz : Z 0 = 0)
    {α : h →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot h α)
    (hx : (R.cartanRootCharacter h α x.val.1 : ℂ) = 1)
    {c : ℂ} (hc : c ≠ 0) (hrate : ∀ p : E × ℝ, α (R.cartanZeroToCartan h (Z p)) = p.2 * c)
    (r : Bool) (hr : R.IsRealCartanRoot h α ↔ r = true) :
    ∃ F : E × ℝ → ℂ, Continuous F ∧
      ((∀ β ∈ P, β ≠ α → β ≠ -α → (R.cartanRootCharacter h β x.val.1 : ℂ) ≠ 1) → F 0 ≠ 0) ∧
      ∀ p : E × ℝ,
        let y := x * R.rhoCoverExp hR hh hP (Z p)
        (R.realRootSign h P y.val.1 : ℂ) * R.weylDenominator h P y =
          (if r then (|p.2| : ℝ) else p.2 : ℝ) * F p := by
  obtain ⟨β, hb, hor⟩ : ∃ β ∈ P, β = α ∨ β = -α := by
    rcases (hP.1 _).mp ha with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hb' := hP.isCartanRoot hb
  obtain ⟨b, hn, he, hx', hr'⟩ : ∃ b : ℂ, b ≠ 0 ∧
      (∀ p : E × ℝ, β (R.cartanZeroToCartan h (Z p)) = p.2 * b) ∧
      (R.cartanRootCharacter h β x.val.1 : ℂ) = 1 ∧ (R.IsRealCartanRoot h β ↔ r = true) := by
    rcases hor with e|e
    · subst β
      exact ⟨c, hc, hrate, hx, hr⟩
    · subst β
      refine ⟨-c, neg_ne_zero.mpr hc, fun p => by simp [hrate], ?_, ?_⟩
      · rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh),
          Units.val_inv_eq_inv_val, hx, inv_one]
      · rw [← hr]
        simp [IsRealCartanRoot, hb', ha]
  let y (p : E × ℝ) := x * R.rhoCoverExp hR hh hP (Z p)
  have hy : Continuous y := continuous_const.mul ((R.continuous_rhoCoverExp hR hh hP).comp hZ)
  have hy0 : y 0 = x := by
    have h := R.rhoCoverExp_add hR hh hP 0 0
    rw [add_zero] at h
    exact show x * R.rhoCoverExp hR hh hP (Z 0) = x by
      rw [hz, show R.rhoCoverExp hR hh hP 0 = 1 from mul_left_cancel (h.symm.trans (mul_one _).symm), mul_one]
  let u (t : ℝ) := b * dslope Complex.exp 0 (-(t * b))
  have hu : Continuous u := continuous_const.mul (continuous_exp_slope.comp
    (Complex.continuous_ofReal.mul continuous_const).neg)
  have hu0 : u 0 ≠ 0 := by simp [u, dslope_same, Complex.deriv_exp, hn]
  let g (t : ℝ) : ℂ := if r then (‖u t‖ : ℂ) else u t
  have hg : Continuous g := by
    unfold g
    split
    · exact Complex.continuous_ofReal.comp hu.norm
    · exact hu
  have hg0 : g 0 ≠ 0 := by unfold g; split <;> simp [hu0]
  have hf (p : E × ℝ) : signedCartanDenominatorFactor (y p).val.1 β =
      ((if r then |p.2| else p.2 : ℝ) : ℂ) * g p.2 := by
    have hf' : cartanDenominatorFactor (y p).val.1 β = p.2 * u p.2 := by
      change 1 - (R.cartanRootCharacter h β (x.val.1 * R.cartanZeroExpToSubgroup hR hh.1 (Z p)) : ℂ)⁻¹ = _
      rw [map_mul, Units.val_mul, hx', one_mul, R.cartanRootCharacter_cartanZeroExp hR hh hb', he]
      exact exp_slope_factor b p.2
    simp only [signedCartanDenominatorFactor, hr', hf', g]
    split <;> simp [Real.norm_eq_abs]
  refine ⟨fun p => ( (y p).val.2 : ℂ) * (g p.2 *
      ∏ γ ∈ P.erase β, signedCartanDenominatorFactor (y p).val.1 γ), ?_, ?_, fun p => ?_⟩
  · exact (Units.continuous_val.comp hy.subtype_val.snd).mul ((hg.comp continuous_snd).mul
      (continuous_finsetProd _ fun γ _ => (continuous_signedFactor γ).comp hy.subtype_val.fst))
  · intro hother
    dsimp only
    rw [hy0]
    refine mul_ne_zero x.val.2.ne_zero (mul_ne_zero hg0 (Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_))
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hγ
    apply (signedFactor_ne_zero_iff _ _).mpr
    apply hother _ hmem
    · rintro rfl
      rcases hor with e | e
      · exact hne e.symm
      · exact hP.2.1 _ hmem (e ▸ hb)
    · intro e
      rcases hor with e' | e'
      · exact hP.2.1 _ (e' ▸ hb) (e ▸ hmem)
      · exact hne (e.trans e'.symm)
  · change (R.realRootSign h P (y p).val.1 : ℂ) * R.weylDenominator h P (y p) = _
    rw [realRootSign_mul_weylDenominator hh, ← Finset.mul_prod_erase _ _ hb, hf]
    dsimp only
    ac_rfl

end Langlands.RealReductive.RealReductiveGroup
