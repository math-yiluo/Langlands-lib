import Langlands.Automorphic.DivisionZeta.WeightedTheta
import Langlands.Automorphic.DivisionZeta.MellinReflection

/-! # The global functional equation for a division unit group -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Classical ENNReal TensorProduct

namespace Langlands.Automorphic.DivisionZeta

/- Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree` would give a
second proof of `Module.Free F A`, and hence a second elaboration of the group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.  The two are definitionally equal, but the
group scheme is reducible and unifying them unfolds its construction; keep the instance path used
by the definitions of the statement module. -/
attribute [-instance] Module.FaithfullyFlat.instOfNontrivialOfFree

open Global CentralSimple GroupScheme AdelicGroupPoints RestrictionSplitCentre
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Nontrivial A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "n" => reducedDegree F A
local notation "rate" => divisionRate F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "P" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => RationalGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure F G)

variable (D : DivisionDomain F A)
local notation "ν" => DivisionDomain.measure D

omit [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] in
set_option maxHeartbeats 1600000 in
private theorem lintegral_slicedZeta_exp_le {Φ : B → ℂ}
    (hΦ : Continuous (rowTest F A Φ)) {a b : H → ℂ}
    (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν) (hb1 : Integrable b ν)
    (hΓ : ∀ (q : Γ) y, b (rationalNormOne F G q * y) = b y)
    (s : ℂ) (t r K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal (K * Real.exp (-(r * t)))) :
    (∫⁻ h : H, ‖(slicedTest F A Φ t h * slicedCoefficient F A D a b h) * mellinWeight rate s t‖ₑ
      ∂μ) ≤ ENNReal.ofReal (K * weightMass F A D a b * Real.exp ((rate * s.re - r) * t)) := by
  have h := slicedZeta_unfold F A D hΦ ha hb ha1 hb1 hΓ t
    (mul_nonneg hK (Real.exp_pos _).le) hBound
  have hm : Measurable (fun h : H => slicedTest F A Φ t h * slicedCoefficient F A D a b h) := by
    have h' := (measurable_slicedZeta F A D hΦ ha hb).comp (measurable_prodMk_left (x := t))
    exact h'
  have he (h : H) :
      ‖(slicedTest F A Φ t h * slicedCoefficient F A D a b h) * mellinWeight rate s t‖ₑ =
        ‖slicedTest F A Φ t h * slicedCoefficient F A D a b h‖ₑ *
          ENNReal.ofReal (Real.exp (rate * s.re * t)) := by
    rw [enorm_mul, ← ofReal_norm (mellinWeight rate s t), norm_mellinWeight]
  simp_rw [he]
  rw [lintegral_mul_const _ hm.enorm]
  refine (mul_le_mul' h.2.2 le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (weightMass_nonneg F A D a b))]
  congr 1
  calc
    _ = K * weightMass F A D a b * (Real.exp (-(r * t)) * Real.exp (rate * s.re * t)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

set_option maxHeartbeats 1600000 in
include hdiv in
private theorem slicedZeta_mellin_unfold {Φ : B → ℂ}
    (hΦ : Continuous (rowTest F A Φ)) (hΦd : IsRowDominated F d (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν) (hb1 : Integrable b ν)
    (hΓ : ∀ (q : Γ) y, b (rationalNormOne F G q * y) = b y)
    (s : ℂ) (hs : (n : ℝ) < s.re) :
    Integrable (fun p : ℝ × H => (slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) *
      mellinWeight rate s p.1) (volume.prod μ) ∧
    Integrable (fun t : ℝ => weightedTheta F A D Φ a b t * mellinWeight rate s t) ∧
    (∫ p : ℝ × H, (slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) *
      mellinWeight rate s p.1 ∂volume.prod μ) =
      ∫ t : ℝ, weightedTheta F A D Φ a b t * mellinWeight rate s t := by
  let f (p : ℝ × H) := (slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) *
    mellinWeight rate s p.1
  have hf : Measurable f := (measurable_slicedZeta F A D hΦ ha hb).mul
    ((continuous_mellinWeight rate s).measurable.comp measurable_fst)
  have hlt : rate * (n : ℝ) < rate * s.re := mul_lt_mul_of_pos_left hs (divisionRate_pos F A)
  obtain ⟨r₁, hr₁, h₁⟩ := exists_between hlt
  let r₂ : ℝ := rate * s.re + 1
  have h₂ : rate * s.re < r₂ := lt_add_one _
  obtain ⟨K₁, hK₁, hBound₁⟩ := divisionDomain_thetaBound F A D hdiv hΦd r₁ hr₁
  obtain ⟨K₂, hK₂, hBound₂⟩ := divisionDomain_thetaBound F A D hdiv hΦd r₂ (hlt.trans h₂)
  let mass := weightMass F A D a b
  let E (t : ℝ) := if t ≤ 0 then K₁ * mass * Real.exp ((rate * s.re - r₁) * t)
    else K₂ * mass * Real.exp ((rate * s.re - r₂) * t)
  have hE₁ : IntegrableOn E (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (sub_pos.mpr h₁) 0).const_mul (K₁ * mass)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [E, mem_Iic.mp ht, ↓reduceIte]
  have hE₂ : IntegrableOn E (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr h₂) 0).const_mul (K₂ * mass)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [E, not_le.mpr (mem_Ioi.mp ht), ↓reduceIte]
  have hE : Integrable E := by
    have he := hE₁.union hE₂
    simpa only [Iic_union_Ioi, integrableOn_univ] using he
  have hEnn (t : ℝ) : 0 ≤ E t := by
    dsimp only [E, mass]
    split_ifs
    · exact mul_nonneg (mul_nonneg hK₁ (weightMass_nonneg F A D a b)) (Real.exp_pos _).le
    · exact mul_nonneg (mul_nonneg hK₂ (weightMass_nonneg F A D a b)) (Real.exp_pos _).le
  have hl (t : ℝ) : (∫⁻ h : H, ‖f (t, h)‖ₑ ∂μ) ≤ ENNReal.ofReal (E t) := by
    by_cases ht : t ≤ 0
    · simp only [E, ht, ↓reduceIte]
      exact lintegral_slicedZeta_exp_le F A D hΦ ha hb ha1 hb1 hΓ s t r₁ K₁ hK₁
        (fun x hx y hy => hBound₁ x hx y hy t)
    · simp only [E, ht, ↓reduceIte]
      exact lintegral_slicedZeta_exp_le F A D hΦ ha hb ha1 hb1 hΓ s t r₂ K₂ hK₂
        (fun x hx y hy => hBound₂ x hx y hy t)
  have hfi : Integrable f (volume.prod μ) := by
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_prod _ hf.enorm.aemeasurable]
    apply (lintegral_mono hl).trans_lt
    have he := hasFiniteIntegral_iff_enorm.mp hE.hasFiniteIntegral
    have hen (t : ℝ) : ‖E t‖ₑ = ENNReal.ofReal (E t) := Real.enorm_eq_ofReal (hEnn t)
    simpa only [hen] using he
  have he (t : ℝ) : (∫ h, f (t, h) ∂μ) = weightedTheta F A D Φ a b t * mellinWeight rate s t := by
    simp only [f, integral_mul_const]
    rw [(slicedZeta_unfold F A D hΦ ha hb ha1 hb1 hΓ t
      (mul_nonneg hK₁ (Real.exp_pos _).le) (fun x hx y hy => hBound₁ x hx y hy t)).2.1]
  refine ⟨hfi, ?_, ?_⟩
  · simpa only [he] using hfi.integral_prod_left
  · change (∫ p, f p ∂volume.prod μ) = _
    rw [integral_prod f hfi]
    simp_rw [he]

/-- The additive coordinate `Multiplicative ℝ ≃ ℝ` as a measurable equivalence, for the
measurable structure of `Multiplicative ℝ` copied from `ℝ`. -/
def multiplicativeToAdd : Multiplicative ℝ ≃ᵐ ℝ where
  toEquiv := Multiplicative.toAdd
  measurable_toFun := fun _ hs => hs
  measurable_invFun := fun _ hs => hs

/-- `multiplicativeToAdd` carries `logVolume` to Lebesgue measure. -/
theorem measurePreserving_multiplicativeToAdd :
    MeasurePreserving multiplicativeToAdd logVolume volume := by
  refine ⟨multiplicativeToAdd.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply multiplicativeToAdd.measurable hs]
  rfl

omit [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] in
/-- The logarithmic coordinate of the scalar ray, as a measurable equivalence onto `ℝ × H`. -/
def logCoordinate : Multiplicative ℝ × H ≃ᵐ ℝ × H :=
  MeasurableEquiv.prodCongr multiplicativeToAdd (MeasurableEquiv.refl H)

omit [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] in
set_option maxHeartbeats 1600000 in
/-- The product Haar measure in logarithmic coordinates is Lebesgue measure times Haar measure. -/
theorem measurePreserving_logCoordinate :
    MeasurePreserving (logCoordinate F A) (divisionProductHaar F A) ((volume : Measure ℝ).prod μ) := by
  have : SigmaFinite logVolume := logVolume_sigmaFinite
  have h' := measurePreserving_multiplicativeToAdd.prod
    (MeasurePreserving.id (Measure.haar : Measure H))
  exact h'

variable (hG : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))

local notation "scale" => ((divisionHaarScalar F A hdiv hG : ℝ) : ℂ)

set_option maxHeartbeats 1600000 in
private theorem zetaIntegral_eq_weighted {Φ : B → ℂ}
    (hΦ : Continuous (rowTest F A Φ)) (hΦd : IsRowDominated F d (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν) (hb1 : Integrable b ν)
    (hΓ : ∀ (q : Γ) y, b (rationalNormOne F G q * y) = b y)
    {f : P → ℂ} (hCoeff : ∀ (t : ℝ) (h : H), f (divisionRay F A t * h.val) = slicedCoefficient F A D a b h)
    (s : ℂ) (hs : (n : ℝ) < s.re) :
    Integrable (zetaIntegrand F A Φ f s) Measure.haar ∧
    Integrable (fun t => weightedTheta F A D Φ a b t * mellinWeight rate s t) ∧
    zetaIntegral F A Φ f s = scale * ∫ t, weightedTheta F A D Φ a b t * mellinWeight rate s t := by
  let E := divisionSplit F A hdiv hG
  have hE := measurePreserving_divisionSplit F A hdiv hG
  have hEm : MeasurableEmbedding E := by
    have h' := (divisionSplit F A hdiv hG).toHomeomorph.measurableEmbedding
    exact h'
  have hL := measurePreserving_logCoordinate F A
  have he (p : Multiplicative ℝ × H) : zetaIntegrand F A Φ f s (E p) =
      (slicedTest F A Φ p.1.toAdd p.2 * slicedCoefficient F A D a b p.2) *
        mellinWeight rate s p.1.toAdd := by
    change zetaIntegrand F A Φ f s (divisionSplit F A hdiv hG p) = _
    unfold zetaIntegrand
    rw [reducedNormAbs_divisionSplit_cpow, divisionSplit_apply, hCoeff,
      (divisionRay_commute F A p.1.toAdd p.2.val).eq]
    rfl
  obtain ⟨hi, hI, hU⟩ := slicedZeta_mellin_unfold F A hdiv D hΦ hΦd ha hb ha1 hb1 hΓ s hs
  refine ⟨?_, hI, ?_⟩
  · apply (hE.integrable_comp_emb hEm).mp
    refine ((integrable_smul_measure ?_ ENNReal.coe_ne_top).mpr ?_)
    · exact_mod_cast (divisionHaarScalar_pos F A hdiv hG).ne'
    · have h' := (hL.integrable_comp_emb (logCoordinate F A).measurableEmbedding).mpr hi
      exact h'.congr (Filter.Eventually.of_forall fun p => (he p).symm)
  · have h1 : zetaIntegral F A Φ f s = ∫ p, zetaIntegrand F A Φ f s (E p)
        ∂(divisionHaarScalar F A hdiv hG • divisionProductHaar F A) :=
      (hE.integral_comp hEm _).symm
    have h2 : (∫ p, zetaIntegrand F A Φ f s (E p) ∂divisionProductHaar F A) =
        ∫ p : ℝ × H, (slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) *
          mellinWeight rate s p.1 ∂(volume.prod μ) := by
      rw [← hL.integral_comp' (fun p : ℝ × H =>
        (slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) * mellinWeight rate s p.1)]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    rw [h1, integral_smul_nnreal_measure, h2, hU, NNReal.smul_def, Complex.real_smul]

set_option maxHeartbeats 1600000 in
private theorem isZetaContinuation_of_mellin {Φ : B → ℂ} {f : P → ℂ} {W V : ℝ → ℂ}
    (hW : Measurable W) (hV : Measurable V) (hWm : HasPositiveExponentialMoments rate W)
    (hVm : HasPositiveExponentialMoments rate V) (a b : ℂ)
    (hP : ∀ t : ℝ, W t + a = (Real.exp (-(rate * (n : ℝ) * t)) : ℂ) * (V (-t) + b))
    (hZ : ∀ s : ℂ, (n : ℝ) < s.re → Integrable (zetaIntegrand F A Φ f s) Measure.haar ∧
      Integrable (fun t : ℝ => W t * mellinWeight rate s t) ∧
      zetaIntegral F A Φ f s = scale * ∫ t : ℝ, W t * mellinWeight rate s t) :
    IsZetaContinuation F A Φ f (fun s => scale * continuedMellin rate n W V a b s) := by
  have hrate := divisionRate_pos F A
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hM : Meromorphic (continuedMellin rate (n : ℝ) W V a b) :=
    meromorphic_continuedMellin hW hV hWm hVm a b
  have hA := analyticOnNhd_continuedMellin hrate hn hW hV hWm hVm a b
  refine ⟨fun s => (MeromorphicAt.const _ s).mul (hM s),
    fun s hs => analyticAt_const.mul (hA s hs), fun s hs => ?_⟩
  obtain ⟨hi, hi', he⟩ := hZ s hs
  exact ⟨hi, (congrArg (fun z : ℂ => scale * z)
    (continuedMellin_eq_integral hrate hn hV hVm a b hP s hs hi')).trans he.symm⟩

set_option maxHeartbeats 1600000 in
include hdiv in
private theorem functionalEquation (u v : L₂) {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ) :
    let f := coefficient F A hG u v
    ∃ Z Zdual : ℂ → ℂ,
      IsZetaContinuation F A Φ f Z ∧
      IsZetaContinuation F A (fourier F A Φ) (fun g => f g⁻¹) Zdual ∧
      FunctionalEquationComparison.MeromorphicEq Z (fun s => Zdual ((n : ℂ) - s)) := by
  obtain ⟨D⟩ := nonempty_divisionDomain F A hG hdiv
  let a (x : H) := star (quotientWeight F A v x)
  let b := quotientWeight F A u
  let W := weightedTheta F A D Φ a b
  let V := weightedTheta F A D (fourier F A Φ) b a
  let a₀ := weightPeriod F A D a b * Φ 0
  let b₀ := weightPeriod F A D a b * fourier F A Φ 0
  have ha := measurable_conjQuotientWeight F A v
  have hb := measurable_quotientWeight F A u
  have ha1 := integrable_conjQuotientWeight F A hG D v
  have hb1 := integrable_quotientWeight F A hG D u
  have haΓ (q : Γ) (y : H) : a (rationalNormOne F G q * y) = a y := by
    exact congrArg star (quotientWeight_rational_mul F A v (rationalLatticeEquiv F A q) y)
  have hbΓ (q : Γ) (y : H) : b (rationalNormOne F G q * y) = b y :=
    quotientWeight_rational_mul F A u (rationalLatticeEquiv F A q) y
  obtain ⟨hc, hd⟩ := rowTest_properties F A hΦ
  obtain ⟨hc', hd'⟩ := rowTest_fourier_properties F A hdiv hΦ
  have hW : Measurable W := measurable_weightedTheta F A D hc ha hb
  have hV : Measurable V := measurable_weightedTheta F A D hc' hb ha
  have hWm := positiveExponentialMoments_of_decay hW
    (weightedTheta_bound F A D hdiv hd ha hb ha1 hb1) rate
  have hVm := positiveExponentialMoments_of_decay hV
    (weightedTheta_bound F A D hdiv hd' hb ha hb1 ha1) rate
  have hP (t : ℝ) : W t + a₀ = (Real.exp (-(rate * (n : ℝ) * t)) : ℂ) * (V (-t) + b₀) :=
    weightedTheta_poisson F A D hdiv hΦ ha hb ha1 hb1 t
  have hZ := zetaIntegral_eq_weighted F A hdiv D hG hc hd ha hb ha1 hb1 hbΓ
    (coefficient_split_integral F A hG hdiv D u v)
  have hZ' := zetaIntegral_eq_weighted F A hdiv D hG hc' hd' hb ha hb1 ha1 haΓ
    (f := fun g => coefficient F A hG u v g⁻¹) (coefficient_inverse_split_integral F A hG hdiv D u v)
  refine ⟨_, _, isZetaContinuation_of_mellin F A hdiv hG hW hV hWm hVm a₀ b₀ hP hZ,
    isZetaContinuation_of_mellin F A hdiv hG hV hW hVm hWm b₀ a₀ (swap_poissonRelation hP) hZ', ?_⟩
  intro z
  exact Filter.Eventually.of_forall fun s => by
    simpa only [Complex.ofReal_natCast] using congrArg (fun w : ℂ => scale * w)
      (continuedMellin_reflection rate (n : ℝ) W V a₀ b₀ s)

set_option maxHeartbeats 4000000 in
/-- The Godement–Jacquet functional equation on the canonical automorphic quotient of the
division algebra, including its automorphic character lines. -/
theorem divisionGlobalZetaFunctionalEquation : DivisionGlobalZetaFunctionalEquationStatement := by
  intro F A _ _ _ _ _ _ _ hdiv G' hG' π' T hT u v Φ hΦ
  have : IsSimpleRing A :=
    letI : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
      (Classical.em (a = 0)).elim Or.inr fun ha => Or.inl (hdiv a ha)
    DivisionRing.isSimpleRing A
  -- The statement elaborates the group scheme with the `Module.Free F A` instance obtained
  -- through faithful flatness, while the definitions it uses (such as `coefficient`) carry the
  -- instance obtained without `Nontrivial A`. The two group schemes are definitionally equal;
  -- checking this unfolds the reducible group scheme once.
  exact functionalEquation F A hdiv hG' (u : Lp ℂ 2 (canonicalMeasure F G')) v hΦ

end Langlands.Automorphic.DivisionZeta
