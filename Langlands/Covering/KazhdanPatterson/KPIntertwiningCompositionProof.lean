import Langlands.Covering.KazhdanPatterson.KPScalarValueBounds

/-! # Length-additive composition of the standard genuine intertwining integrals -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory TopologicalSpace

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation InversionRoot inversionCoordinates
  permutationInversionCount)
open GeneralLinear.PositiveSpherical (spherical intertwining weylAction)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Transporting an intertwiner along an equality of target data and composing it with a second
intertwiner does not change scalar values. -/
theorem scalarValue_eqRec_comp {P Q R R' : KPPrincipalSeriesCharacter σ D ε} (e : R = R')
    (J : KPPrincipalSeriesIntertwiner hn Q R) (K : KPPrincipalSeriesIntertwiner hn P Q)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    R'.scalarValue hn
        (((Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn Q) J e).comp K) f) x =
      R.scalarValue hn (J (K f)) x := by
  subst e
  rfl

end General

/-! ### Matrices of size zero -/

section Zero

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 0 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- For matrices of size zero the lifted intertwining subgroup is trivial. -/
theorem eq_one_of_kpIntertwiningSubgroup_zero {g : σ.Extension}
    (a : kpIntertwiningSubgroup σ D hn g) : a = 1 := by
  let B := BlockShape.singletons 0
  let hA := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center hA).default
  obtain ⟨b, hb⟩ : a.val ∈ s.val.range := a.property.1
  have hb1 : b = 1 := Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0))
  apply Subtype.ext
  rw [← hb, hb1, map_one]
  rfl

/-- For matrices of size zero, integration against a Haar measure with the specified mass on the
integral points is evaluation at the identity times that mass. -/
theorem integral_kpIntertwining_zero (μF : @Measure F (borel F))
    (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {w : Equiv.Perm (Fin 0)} {g : σ.Extension}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF w g μ)
    (φ : kpIntertwiningSubgroup σ D hn g → ℂ) :
    Integrable φ μ ∧
      ∫ a, φ a ∂μ = (μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount 0 w).toReal •
        φ 1 := by
  let : MeasurableSpace F := borel F
  let : μF.IsAddHaarMeasure := hF
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  have hK : μ (kpIntegralIntertwiningSubgroup σ D hn g : Set U) =
      μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount 0 w := hμ.2
  have huniv : μ Set.univ =
      μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount 0 w := by
    rw [← hK]
    congr 1
    ext a
    simp only [Set.mem_univ, true_iff]
    rw [eq_one_of_kpIntertwiningSubgroup_zero hn a]
    exact (kpIntegralIntertwiningSubgroup σ D hn g).one_mem
  have hφ : φ = fun _ => φ 1 :=
    funext fun a => by rw [eq_one_of_kpIntertwiningSubgroup_zero hn a]
  have hfin : μF (FML.ringOfIntegers F : Set F) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top
  have : IsFiniteMeasure μ := ⟨by rw [huniv]; exact (ENNReal.pow_ne_top hfin).lt_top⟩
  rw [hφ]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, measureReal_def, huniv]

/-- Composition for matrices of size zero: all three integrals are evaluations, and the masses
multiply by length additivity. -/
theorem hasKPIntertwiningIntegral_comp_zero (P : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin 0)} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation 0 F w₁) (h₂ : projection σ g₂ = permutation 0 F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = permutation 0 F (w₁ * w₂))
    (hlen : permutationInversionCount 0 (w₁ * w₂) =
      permutationInversionCount 0 w₁ + permutationInversionCount 0 w₂)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂))
      (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    (I₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₂))
    (I₁ : KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂) ((P.weylTwist h₂).weylTwist h₁))
    (H₂ : HasKPIntertwiningIntegral hn P h₂ μ₂ I₂)
    (H₁ : HasKPIntertwiningIntegral hn (P.weylTwist h₂) h₁ μ₁ I₁) :
    HasKPIntertwiningIntegral hn P h₁₂ μ₁₂
      ((Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂)) I₁
        (P.weylTwist_mul h₁ h₂ h₁₂)).comp I₂) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f x integrand
  have h₁₂' := integral_kpIntertwining_zero hn μF hF hμ₁₂ integrand
  refine ⟨h₁₂'.1, ?_⟩
  rw [h₁₂'.2, scalarValue_eqRec_comp hn]
  have e₁ : ((P.weylTwist h₂).weylTwist h₁).scalarValue hn (I₁ (I₂ f)) x =
      ∫ b, (P.weylTwist h₂).scalarValue hn (I₂ f) (g₁⁻¹ * b.val * x) ∂μ₁ :=
    (H₁ (I₂ f) x).2
  have e₁' := (integral_kpIntertwining_zero hn μF hF hμ₁
    fun b => (P.weylTwist h₂).scalarValue hn (I₂ f) (g₁⁻¹ * b.val * x)).2
  have e₂ : (P.weylTwist h₂).scalarValue hn (I₂ f)
        (g₁⁻¹ * (1 : kpIntertwiningSubgroup σ D hn g₁).val * x) =
      ∫ a, P.scalarValue hn f
        (g₂⁻¹ * a.val * (g₁⁻¹ * (1 : kpIntertwiningSubgroup σ D hn g₁).val * x)) ∂μ₂ :=
    (H₂ f _).2
  have e₂' := (integral_kpIntertwining_zero hn μF hF hμ₂ fun a => P.scalarValue hn f
    (g₂⁻¹ * a.val * (g₁⁻¹ * (1 : kpIntertwiningSubgroup σ D hn g₁).val * x))).2
  rw [e₁, e₁', e₂, e₂', smul_smul, hlen, pow_add, ENNReal.toReal_mul]
  change _ = _ • P.scalarValue hn f ((g₁ * g₂)⁻¹ * (1 : σ.Extension) * x)
  congr 2
  simp only [OneMemClass.coe_one, mul_one]
  group

end Zero

/-! ### Matrices of positive size -/

section Succ

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

theorem projection_inv_mul_kpInversionLift_mul {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (X : InversionRoot w → F) (y : σ.Extension) :
    projection σ (g⁻¹ * kpInversionLift σ hn w X * y) =
      (permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * projection σ y := by
  rw [map_mul, map_mul, map_inv, hg, projection_kpInversionLift]

/-- The positive intertwining integral at a projection, written on the cover. -/
theorem intertwining_projection [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (Φ : GeneralLinear (m + 1) F → ℝ≥0∞)
    (y : σ.Extension) :
    intertwining μF w Φ (projection σ y) =
      ∫⁻ X, Φ (projection σ (g⁻¹ * kpInversionLift σ hn w X * y))
        ∂Measure.pi fun _ : InversionRoot w => μF := by
  simp only [projection_inv_mul_kpInversionLift_mul hn hg]
  rfl

/-- If the scalar integral converges absolutely for every input, then the positive intertwining
integral of the spherical function of the exponent character is finite. -/
theorem intertwining_spherical_lt_top_of_hasIntegral {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (P : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (μF : @Measure F (borel F))
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (H : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (y : σ.Extension) :
    letI : MeasurableSpace F := borel F
    letI : BorelSpace F := ⟨rfl⟩
    intertwining μF w (spherical hπ (P.exponentCharacter hn π)) (projection σ y) < ⊤ := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨f₀, y₀, hy₀⟩ := P.exists_scalarValue_ne_zero hn
  obtain ⟨s, M, hM⟩ := P.exists_spherical_le_sum hn hπ f₀ hy₀
  have hS := P.continuous_scalarValue hn f₀
  have hL := continuous_kpInversionLift D hn w
  have hmeas : ∀ c ∈ s, Measurable fun X : InversionRoot w → F =>
      ‖P.scalarValue hn f₀ (g⁻¹ * kpInversionLift σ hn w X * (y * c))‖ₑ := fun c _ =>
    (continuous_enorm.comp (hS.comp ((continuous_const.mul hL).mul continuous_const))).measurable
  rw [intertwining_projection hn μF hg]
  calc ∫⁻ X, spherical hπ (P.exponentCharacter hn π)
          (projection σ (g⁻¹ * kpInversionLift σ hn w X * y))
          ∂(Measure.pi fun _ : InversionRoot w => μF)
      ≤ ∫⁻ X, (M : ℝ≥0∞) * ∑ c ∈ s,
          ‖P.scalarValue hn f₀ (g⁻¹ * kpInversionLift σ hn w X * (y * c))‖ₑ
          ∂(Measure.pi fun _ : InversionRoot w => μF) :=
        lintegral_mono fun X => (hM _).trans_eq (by simp only [mul_assoc])
    _ = (M : ℝ≥0∞) * ∑ c ∈ s, ∫⁻ X,
          ‖P.scalarValue hn f₀ (g⁻¹ * kpInversionLift σ hn w X * (y * c))‖ₑ
          ∂(Measure.pi fun _ : InversionRoot w => μF) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum s hmeas]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.mpr fun c _ => ?_)
        have hi := (integrable_kpInversionMeasure_iff hg μF _).mp (H f₀ (y * c)).1
        exact hi.2

/-- Composition for matrices of positive size. -/
theorem hasKPIntertwiningIntegral_comp_succ (P : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin (m + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (m + 1) F w₁)
    (h₂ : projection σ g₂ = permutation (m + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = permutation (m + 1) F (w₁ * w₂))
    (hlen : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂))
      (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    (I₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₂))
    (I₁ : KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂) ((P.weylTwist h₂).weylTwist h₁))
    (H₂ : HasKPIntertwiningIntegral hn P h₂ μ₂ I₂)
    (H₁ : HasKPIntertwiningIntegral hn (P.weylTwist h₂) h₁ μ₁ I₁) :
    HasKPIntertwiningIntegral hn P h₁₂ μ₁₂
      ((Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂)) I₁
        (P.weylTwist_mul h₁ h₂ h₁₂)).comp I₂) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain rfl := eq_kpInversionMeasure h₁ μF μ₁ hμ₁
  obtain rfl := eq_kpInversionMeasure h₂ μF μ₂ hμ₂
  obtain rfl := eq_kpInversionMeasure h₁₂ μF μ₁₂ hμ₁₂
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  have hCP : intertwining μF w₂ (spherical hπ (P.exponentCharacter hn π)) 1 < ⊤ := by
    have h := intertwining_spherical_lt_top_of_hasIntegral hn hπ P h₂ μF H₂ 1
    rwa [map_one] at h
  have hQχ : (P.weylTwist h₂).exponentCharacter hn π =
      weylAction F w₂ (P.exponentCharacter hn π) :=
    P.exponentCharacter_weylTwist hn hπ h₂
  intro f x integrand
  let Φ : (InversionRoot w₂ → F) × (InversionRoot w₁ → F) → ℂ := fun X =>
    P.scalarValue hn f (g₂⁻¹ * kpInversionLift σ hn w₂ X.1 *
      (g₁⁻¹ * kpInversionLift σ hn w₁ X.2 * x))
  have hS := P.continuous_scalarValue hn f
  have hL₁ := continuous_kpInversionLift D hn w₁
  have hL₂ := continuous_kpInversionLift D hn w₂
  have hL₁₂ := continuous_kpInversionLift D hn (w₁ * w₂)
  have hΦc : Continuous Φ :=
    hS.comp ((continuous_const.mul (hL₂.comp continuous_fst)).mul
      ((continuous_const.mul (hL₁.comp continuous_snd)).mul continuous_const))
  obtain ⟨M, hM⟩ := P.exists_enorm_scalarValue_le hn hπ f
  -- The inner integral is bounded by the spherical function of the twisted exponent character.
  have hinner : ∀ y : σ.Extension,
      ∫⁻ X₂, ‖P.scalarValue hn f (g₂⁻¹ * kpInversionLift σ hn w₂ X₂ * y)‖ₑ
          ∂(Measure.pi fun _ : InversionRoot w₂ => μF) ≤
        (M : ℝ≥0∞) * intertwining μF w₂ (spherical hπ (P.exponentCharacter hn π)) 1 *
          spherical hπ ((P.weylTwist h₂).exponentCharacter hn π) (projection σ y) := by
    intro y
    calc ∫⁻ X₂, ‖P.scalarValue hn f (g₂⁻¹ * kpInversionLift σ hn w₂ X₂ * y)‖ₑ
            ∂(Measure.pi fun _ : InversionRoot w₂ => μF)
        ≤ ∫⁻ X₂, (M : ℝ≥0∞) * spherical hπ (P.exponentCharacter hn π)
            (projection σ (g₂⁻¹ * kpInversionLift σ hn w₂ X₂ * y))
            ∂(Measure.pi fun _ : InversionRoot w₂ => μF) :=
          lintegral_mono fun X₂ => hM _
      _ = (M : ℝ≥0∞) * intertwining μF w₂ (spherical hπ (P.exponentCharacter hn π))
            (projection σ y) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, intertwining_projection hn μF h₂]
      _ = _ := by
          rw [GeneralLinear.PositiveSpherical.intertwining_spherical hπ μF w₂
            (P.exponentCharacter hn π) (projection σ y), hQχ, mul_assoc]
  -- Tonelli: the iterated integral of the absolute value is finite.
  have hfin : ∫⁻ X, ‖Φ X‖ₑ ∂((Measure.pi fun _ : InversionRoot w₂ => μF).prod
      (Measure.pi fun _ : InversionRoot w₁ => μF)) < ⊤ := by
    rw [lintegral_prod_symm (fun X => ‖Φ X‖ₑ) (continuous_enorm.comp hΦc).measurable.aemeasurable]
    calc ∫⁻ X₁, ∫⁻ X₂, ‖Φ (X₂, X₁)‖ₑ ∂(Measure.pi fun _ : InversionRoot w₂ => μF)
            ∂(Measure.pi fun _ : InversionRoot w₁ => μF)
        ≤ ∫⁻ X₁, (M : ℝ≥0∞) * intertwining μF w₂ (spherical hπ (P.exponentCharacter hn π)) 1 *
            spherical hπ ((P.weylTwist h₂).exponentCharacter hn π)
              (projection σ (g₁⁻¹ * kpInversionLift σ hn w₁ X₁ * x))
            ∂(Measure.pi fun _ : InversionRoot w₁ => μF) :=
          lintegral_mono fun X₁ => hinner (g₁⁻¹ * kpInversionLift σ hn w₁ X₁ * x)
      _ = (M : ℝ≥0∞) * intertwining μF w₂ (spherical hπ (P.exponentCharacter hn π)) 1 *
            intertwining μF w₁ (spherical hπ ((P.weylTwist h₂).exponentCharacter hn π))
              (projection σ x) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hCP.ne),
            intertwining_projection hn μF h₁]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hCP)
          (intertwining_spherical_lt_top_of_hasIntegral hn hπ (P.weylTwist h₂) h₁ μF H₁ x)
  have hΦi : Integrable Φ ((Measure.pi fun _ : InversionRoot w₂ => μF).prod
      (Measure.pi fun _ : InversionRoot w₁ => μF)) := ⟨hΦc.aestronglyMeasurable, hfin⟩
  -- The product map of inversion coordinates.
  let e : (InversionRoot w₂ → F) × (InversionRoot w₁ → F) → InversionRoot (w₁ * w₂) → F :=
    fun X => inversionCoordinates (w₁ * w₂) (GeneralLinear.inversionProduct hlen
      ((inversionCoordinates w₂).symm X.1) ((inversionCoordinates w₁).symm X.2))
  have hp : MeasurePreserving e ((Measure.pi fun _ : InversionRoot w₂ => μF).prod
      (Measure.pi fun _ : InversionRoot w₁ => μF))
      (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) :=
    GeneralLinear.inversionProduct_measurePreserving hlen μF
  let ψ : (InversionRoot (w₁ * w₂) → F) → ℂ := fun Y =>
    P.scalarValue hn f ((g₁ * g₂)⁻¹ * kpInversionLift σ hn (w₁ * w₂) Y * x)
  have hψc : Continuous ψ :=
    hS.comp ((continuous_const.mul hL₁₂).mul continuous_const)
  have hψe : ψ ∘ e = Φ := by
    funext X
    change P.scalarValue hn f ((g₁ * g₂)⁻¹ * kpInversionLift σ hn (w₁ * w₂) (e X) * x) =
      P.scalarValue hn f (g₂⁻¹ * kpInversionLift σ hn w₂ X.1 *
        (g₁⁻¹ * kpInversionLift σ hn w₁ X.2 * x))
    rw [show kpInversionLift σ hn (w₁ * w₂) (e X) =
        g₁ * kpInversionLift σ hn w₂ X.1 * g₁⁻¹ * kpInversionLift σ hn w₁ X.2 from
      (kpInversionLift_mul hlen h₁ X.1 X.2).symm]
    congr 1
    group
  have hψi : Integrable ψ (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) := by
    rw [← hp.map_eq]
    refine (integrable_map_measure hψc.aestronglyMeasurable hp.measurable.aemeasurable).mpr ?_
    rw [hψe]
    exact hΦi
  have hψΦ : ∫ Y, ψ Y ∂(Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) =
      ∫ X, Φ X ∂((Measure.pi fun _ : InversionRoot w₂ => μF).prod
        (Measure.pi fun _ : InversionRoot w₁ => μF)) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hψc.aestronglyMeasurable, ← hψe]
    rfl
  -- The iterated integral is the composition of the two scalar integrals.
  have hLHS : ((P.weylTwist h₂).weylTwist h₁).scalarValue hn (I₁ (I₂ f)) x =
      ∫ X₁, ∫ X₂, Φ (X₂, X₁) ∂(Measure.pi fun _ : InversionRoot w₂ => μF)
        ∂(Measure.pi fun _ : InversionRoot w₁ => μF) := by
    have e₁ : ((P.weylTwist h₂).weylTwist h₁).scalarValue hn (I₁ (I₂ f)) x =
        ∫ b, (P.weylTwist h₂).scalarValue hn (I₂ f) (g₁⁻¹ * b.val * x)
          ∂(kpInversionMeasure D hn h₁ μF) :=
      (H₁ (I₂ f) x).2
    rw [e₁, integral_kpInversionMeasure h₁ μF]
    congr 1
    funext X₁
    have e₂ : (P.weylTwist h₂).scalarValue hn (I₂ f) (g₁⁻¹ * kpInversionLift σ hn w₁ X₁ * x) =
        ∫ a, P.scalarValue hn f (g₂⁻¹ * a.val * (g₁⁻¹ * kpInversionLift σ hn w₁ X₁ * x))
          ∂(kpInversionMeasure D hn h₂ μF) :=
      (H₂ f _).2
    exact e₂.trans (integral_kpInversionMeasure h₂ μF _)
  refine ⟨(integrable_kpInversionMeasure_iff h₁₂ μF integrand).mpr hψi, ?_⟩
  rw [scalarValue_eqRec_comp hn]
  calc ((P.weylTwist h₂).weylTwist h₁).scalarValue hn (I₁ (I₂ f)) x
      = ∫ X₁, ∫ X₂, Φ (X₂, X₁) ∂(Measure.pi fun _ : InversionRoot w₂ => μF)
          ∂(Measure.pi fun _ : InversionRoot w₁ => μF) := hLHS
    _ = ∫ X, Φ X ∂((Measure.pi fun _ : InversionRoot w₂ => μF).prod
          (Measure.pi fun _ : InversionRoot w₁ => μF)) := (integral_prod_symm Φ hΦi).symm
    _ = ∫ Y, ψ Y ∂(Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) := hψΦ.symm
    _ = ∫ a, integrand a ∂(kpInversionMeasure D hn h₁₂ μF) :=
        (integral_kpInversionMeasure h₁₂ μF integrand).symm

end Succ

/-- Kazhdan–Patterson, Proposition I.2.3(a): for a length-additive product, the composition of
the two absolutely convergent standard intertwining integrals is the absolutely convergent
standard intertwining integral of the product, with the product lift and compatible Haar
scales. -/
theorem kpIntertwiningComposition : KPIntertwiningCompositionStatement.{u} := by
  intro F _ _ _ _ r
  cases r with
  | zero =>
    intro n σ D hn ε P w₁ w₂ g₁ g₂ h₁ h₂ hlen h₁₂ μF hF μ₁ μ₂ μ₁₂ hμ₁ hμ₂ hμ₁₂ Q I₂ I₁ H₂ H₁ I
    exact hasKPIntertwiningIntegral_comp_zero hn P h₁ h₂ h₁₂ hlen μF hF hμ₁ hμ₂ hμ₁₂ I₂ I₁ H₂ H₁
  | succ m =>
    intro n σ D hn ε P w₁ w₂ g₁ g₂ h₁ h₂ hlen h₁₂ μF hF μ₁ μ₂ μ₁₂ hμ₁ hμ₂ hμ₁₂ Q I₂ I₁ H₂ H₁ I
    exact hasKPIntertwiningIntegral_comp_succ hn P h₁ h₂ h₁₂ hlen μF hF hμ₁ hμ₂ hμ₁₂ I₂ I₁ H₂ H₁

end Langlands.KazhdanPatterson
