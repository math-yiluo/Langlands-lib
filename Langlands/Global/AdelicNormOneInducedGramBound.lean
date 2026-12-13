import Langlands.Global.AdelicInducedInnerProductNormOne
import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # Bounds for the norm-one restriction of an inducing family -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Langlands.Global

/-- A fixed value of a positive multiple of a Gram form gives a uniform bound
on pairing the corresponding linear combinations with a fixed square-integrable test. -/
theorem exists_integral_norm_le_of_fixed_gram {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {m : ℕ} {f : Fin m → X → ℂ} {t : X → ℂ} (hf : ∀ i, MemLp (f i) 2 ν) (ht : MemLp t 2 ν)
    {A : Fin m → Fin m → ℂ} {C : ℝ} (hC : 0 < C)
    (hA : ∀ i j, A i j = (C : ℂ) * ∫ x, f i x * conj (f j x) ∂ν) (s : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Fin m → ℂ, (∑ i, ∑ j, c i * conj (c j) * A i j) = s →
      ‖∫ x, (∑ i, c i * f i x) * conj (t x) ∂ν‖ ≤ B := by
  let v (i : Fin m) := (hf i).toLp (f i)
  let u := ht.toLp t
  have hGram (i j : Fin m) : A i j = (C : ℂ) * ⟪v j, v i⟫_ℂ := by
    rw [hA, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hf i).coeFn_toLp, (hf j).coeFn_toLp] with x hi hj
    rw [RCLike.inner_apply', show v j x = f j x from hj, show v i x = f i x from hi]
    exact mul_comm _ _
  refine ⟨‖u‖ * Real.sqrt (‖s‖ / C), by positivity, fun c hc => ?_⟩
  let w := ∑ i, c i • v i
  have hs : s = (C : ℂ) * ⟪w, w⟫_ℂ := by
    rw [← hc]
    simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hGram]
    ring
  have hw : ‖s‖ = C * ‖w‖ ^ 2 := by
    rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, inner_self_eq_norm_sq_to_K,
      norm_pow, RCLike.norm_ofReal, abs_norm]
  have he : ⇑w =ᵐ[ν] fun x => ∑ i, c i * f i x := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), ⇑(c i • v i : Lp ℂ 2 ν) =ᵐ[ν] c i • f i :=
      fun i _ => (Lp.coeFn_smul _ _).trans ((hf i).coeFn_toLp.const_smul (c i))
    refine (eventuallyEq_sum hi).trans (Filter.Eventually.of_forall fun x => ?_)
    simp [Finset.sum_apply]
  have hpair : (∫ x, (∑ i, c i * f i x) * conj (t x) ∂ν) = ⟪u, w⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he, ht.coeFn_toLp] with x hx htx
    rw [RCLike.inner_apply', show u x = t x from htx, hx]
    exact mul_comm _ _
  rw [hpair, hw, mul_div_cancel_left₀ _ hC.ne', Real.sqrt_sq (norm_nonneg w)]
  exact norm_inner_le_norm u w

namespace StandardParabolicFamily

open GroupScheme AdelicGroupPoints InducedInnerProductIntegrable Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "Q₁" => NormOneRationalQuotient F M
local notation "dK" => compactHaarProbability F G K hKc
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "A" => AdelicGroupPoints F G
local notation "Sq" => IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J)

/-- Restriction to a compact factor and the norm-one Levi quotient, evaluated
using the chosen representatives of the rational cosets. -/
def normOneInducedRestriction (φ : A → ℂ) (z : K × Q₁) : ℂ :=
  φ (map F P G (fam.p J) (map F M P (fam.l J) z.2.out.val) * z.1.val)

local notation "res" => fam.normOneInducedRestriction J (K := K)

set_option maxHeartbeats 1300000 in
/-- Square-integrable inducing forms restrict to `L²` for the product measure. -/
theorem memLp_normOneInducedRestriction {φ : A → ℂ} (hφ : Sq φ) :
    MemLp (res φ) 2 ((dK).prod dM) := by
  have hc : Continuous (res φ) := by
    let H (k : K) (m : normOneSubgroup F M) :=
      φ (map F P G (fam.p J) (map F M P (fam.l J) m.val) * k.val)
    have hH : Continuous (fun z : K × normOneSubgroup F M => H z.1 z.2) :=
      hφ.1.2.1.1.comp (((map F P G (fam.p J)).continuous.comp
        ((map F M P (fam.l J)).continuous.comp (continuous_subtype_val.comp continuous_snd))).mul
          (continuous_subtype_val.comp continuous_fst))
    refine LeftCosetSpace.continuous_out_of_invariant (rationalNormOneSubgroup F M) H hH ?_
    intro k b hb m
    obtain ⟨q, hq⟩ := hb
    have hb' : b.val ∈ rationalSubgroup F M := ⟨q, congrArg Subtype.val hq⟩
    exact form_rational_mul hφ.1.1 hb' m.val k.val
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hKc rho hsmooth hcalc
      hφ.1 hφ.2.1).mp hφ)

set_option maxHeartbeats 1600000 in
/-- A bound for the compact average, uniform over the level set of the weighted
induced Gram form. The test only needs a square-integrable restriction. -/
theorem exists_normOneInducedRestriction_pairing_bound
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβ1 : ∫ y, β y = 1)
    {m : ℕ} {ψ : Fin m → A → ℂ} (hψ : ∀ i, Sq (ψ i)) {test : A → ℂ}
    (ht : MemLp (res test) 2 ((dK).prod dM)) (s : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Fin m → ℂ,
      (∑ i, ∑ j, c i * conj (c j) *
        inducedInnerProduct K hKc (fam.p J) (fam.l J) μM e β (ψ i) (ψ j)) = s →
      ‖∫ z, (∑ i, c i * res (ψ i) z) * conj (res test z) ∂(dK).prod dM‖ ≤ B := by
  have hm := fun i => fam.memLp_normOneInducedRestriction J hKc rho hsmooth hcalc (hψ i)
  let : IsFiniteMeasure dM := connectedReductiveFiniteVolume F M (fam.isCompatible J).levi.isConnectedReductive
  obtain ⟨C, hC, hEq⟩ := exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct K hKc
    (p := fam.p J) (fam.isCompatible J).levi μM e hβc hβ1
  refine exists_integral_norm_le_of_fixed_gram hm ht hC (fun i j => ?_) s
  have hi (a : Fin m) : IsLeftInvariantUnder F G
      (parabolicLeviRationalImage F (fam.p J) (fam.l J)) (ψ a) :=
    fun g hg => (hψ a).1.1 g ((show parabolicLeviRationalImage F (fam.p J) (fam.l J) ≤
      parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J) from le_sup_right) hg)
  have hint : Integrable (fun z => res (ψ i) z * conj (res (ψ j) z)) ((dK).prod dM) :=
    (hm i).integrable_mul (hm j).star
  rw [hEq (hψ i).1.2.1.1 (hψ j).1.2.1.1 (hi i) (hi j) (hψ i).2.1 (hψ j).2.1,
    integral_prod _ hint]
  rfl

end StandardParabolicFamily
end Langlands.Global
