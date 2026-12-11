import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.KappaJacquetSlopeCharacter
import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.RadicalConjugationPushforward
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular

/-! # The Weyl integrand on a contracting block chamber -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory QuotientIntegration
  TraceFormula TwistedVanDijk _root_.Topology
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  unipotentSubgroup_locallyCompact unipotentSubgroup_secondCountable

universe u v uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

section Discriminant

variable {n : ℕ} (B : BlockShape n)

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- In the ordered block chamber the ambient absolute discriminant is the product
of the block absolute discriminants times the inverse upper parabolic modulus. -/
theorem weylDiscriminant_eq_block_prod_inv_modulus (φ : F →+* E)
    (hφ : ∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    (m : B.Levi F) (s : B.Levi E) (a : Fin n → Eˣ)
    (ha : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) *
      B.leviEmbedding E s = Iwasawa.diagonalUnits a)
    (hlt : ∀ i j, B.coordinateBlock i < B.coordinateBlock j →
      ValuativeRel.valuation E (a i : E) < ValuativeRel.valuation E (a j : E)) :
    residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F m)) =
      (∏ i, residueAbsoluteNNReal F (weylDiscriminant (m i))) *
        ((LocalFieldData.ofInstances F).leviModulus B m : ℝ≥0)⁻¹ := by
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_inv]
  change LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (B.leviEmbedding F m)) =
    (∏ i, LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (m i))) *
      (((LocalFieldData.ofInstances F).leviModulus B m : ℝ≥0) : ℝ)⁻¹
  rw [Jacquet.slopeDiscriminant F E φ hφ B m s a ha hlt, LocalFieldData.leviModulus_apply]
  simp only [Units.coe_prod, NNReal.coe_prod, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    NNReal.coe_div, NNReal.coe_pow, LocalFieldData.determinantNorm_coe,
    TwistedLocalDescent.normalizedAbs_ofInstances, Matrix.GeneralLinearGroup.val_det_apply,
    ← Finset.prod_inv_distrib, inv_div]

end Discriminant

section Weyl

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : BlockShape (n + 1))

variable [LocallyCompactSpace (B.Levi F)] [MeasurableSpace (GeneralLinear (n + 1) F)]
  [BorelSpace (GeneralLinear (n + 1) F)] [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]

/-- At a regular point of the ordered block chamber, the determinant-weighted
orbital integral times the ambient local character and absolute discriminant
is the corresponding Levi product for the weighted constant term and the
normalized Jacquet character, times the ambient volume of the standard
maximal compact subgroup. -/
def KappaJacquetChamberWeylStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : BlockShape (n + 1))
    [LocallyCompactSpace (B.Levi F)] [MeasurableSpace (GeneralLinear (n + 1) F)]
    [BorelSpace (GeneralLinear (n + 1) F)] [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
    (ρ : Representation ℂ (GeneralLinear (n + 1) F) V) (κ : Fˣ →* Circle) (φ : F →+* E) : Prop :=
  IsClosedEmbedding φ →
  (∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) →
  ∀ (hκ : Continuous κ) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (hA : IsKappaIntertwiner κ ρ A)
    (hJ : IsAdmissible (B.normalizedJacquetOf ((LocalFieldData.ofInstances F).leviModulus B) ρ))
    (m : B.Levi F),
    let g := B.leviEmbedding F m
    ∀ (hreg : IsRegularSemisimple g) (s : B.Levi E) (a : Fin (n + 1) → Eˣ),
      (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ g *
        B.leviEmbedding E s = Iwasawa.diagonalUnits a →
      (∀ i j, B.coordinateBlock i = B.coordinateBlock j →
        ValuativeRel.valuation E (a i : E) = ValuativeRel.valuation E (a j : E)) →
      (∀ i j, B.coordinateBlock i < B.coordinateBlock j →
        ValuativeRel.valuation E (a i : E) < ValuativeRel.valuation E (a j : E)) →
      let hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B m hreg
      ∀ (μG : Measure (GeneralLinear (n + 1) F)) [μG.IsHaarMeasure]
        (μCG : Measure (glCentralizer g))
        [μCG.IsHaarMeasure] [μCG.IsMulRightInvariant]
        (νG : Measure (LeftQuotient (glCentralizer g))),
        IsCompatible _ μG μCG νG →
        ∀ (μCM : Measure (twistedCentralizer (MonoidHom.id (B.Levi F)) m))
          [μCM.IsHaarMeasure] [μCM.IsMulRightInvariant],
          μCM.map (leviCentralizerEquiv B m hC) = μCG →
          ∀ (νM : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi F)) m))),
            IsCompatible _ (orbitalDescentLeviHaar F B) μCM νM →
            ∀ (f : SchwartzBruhat (GeneralLinear (n + 1) F)) {c d : ℂ},
              HasTwistedCharacterValue ρ hρ A g c →
              HasTwistedCharacterValue
                (B.normalizedJacquetOf ((LocalFieldData.ofInstances F).leviModulus B) ρ) hJ
                (kappaNormalizedJacquetEnd B hA) m d →
              (residueAbsoluteNNReal F (weylDiscriminant g) : ℂ) * c *
                kappaOrbitalIntegral κ g νG f =
                (μG.real (integralGL F (n + 1)) : ℂ) *
                  ((∏ i, residueAbsoluteNNReal F (weylDiscriminant (m i)) : ℝ≥0) : ℂ) * d *
                  leviKappaOrbitalIntegral κ B m νM (kappaParabolicConstantTerm F B κ hκ f)

theorem kappaJacquetChamberWeyl {ρ : Representation ℂ (GeneralLinear (n + 1) F) V}
    {κ : Fˣ →* Circle} {φ : F →+* E} : KappaJacquetChamberWeylStatement B ρ κ φ := by
  intro hφ hφv hκ hρ A hA hJ m g hreg s a ha heq hlt hC μG _ μCG _ _ νG hνG
    μCM _ _ hmap νM hνM f c d hc hd
  let δ := (LocalFieldData.ofInstances F).leviModulus B
  let e := leviCentralizerEquiv B m hC
  have hiff : (∀ x ∈ glCentralizer g, (κ.comp determinant) x = 1) ↔
      (∀ x ∈ twistedCentralizer (MonoidHom.id (B.Levi F)) m, leviKappaCharacter κ B x = 1) := by
    constructor
    · exact fun h x hx => h _ (e ⟨x, hx⟩).property
    · intro h x hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      have hxy : B.leviEmbedding F y.val = x := congrArg Subtype.val hy
      rw [← hxy]
      exact h y.val y.property
  by_cases hωG : ∀ x ∈ glCentralizer g, (κ.comp determinant) x = 1
  · have hωM := hiff.mp hωG
    let R := relativeParabolicDiscriminant B F m
    let r := residueAbsoluteNNReal F R
    let p : ℝ≥0 := ∏ i, residueAbsoluteNNReal F (weylDiscriminant (m i))
    have hR : R ≠ 0 := relativeParabolicDiscriminant_ne_zero B hreg
    have hD : residueAbsoluteNNReal F (weylDiscriminant g) = p * r := by
      dsimp only [g, p, r, R]
      rw [weylDiscriminant_leviEmbedding_of_conj B φ m s a ha, map_mul, map_prod]
    have hgne : weylDiscriminant g ≠ 0 := by
      obtain ⟨hunit, hdet⟩ := det_ordinaryWeylDifferential g hreg
      exact hdet ▸ hunit.ne_zero
    have hp : p ≠ 0 := by
      intro hz
      exact (map_ne_zero (residueAbsoluteNNReal F)).mpr hgne (by rw [hD, hz, zero_mul])
    have hr : r = (δ m : ℝ≥0)⁻¹ :=
      mul_left_cancel₀ hp (hD.symm.trans (weylDiscriminant_eq_block_prod_inv_modulus B φ hφv
        m s a ha hlt))
    have hscale : r * ((NNReal.sqrt r)⁻¹ * NNReal.sqrt (δ m : ℝ≥0)) = 1 := by
      rw [hr, NNReal.sqrt_inv, inv_inv, NNReal.mul_self_sqrt, inv_mul_cancel₀ (δ m).ne_zero]
    have hpush (x : B.Levi F) :
        (orbitalDescentRadicalHaar (E := F) B).map
          (twistedRadicalFibre (1 : F ≃ₐ[F] F) B (x⁻¹ * m * x)) =
        ((NNReal.sqrt r)⁻¹ * NNReal.sqrt (δ (x⁻¹ * m * x) : ℝ≥0)) •
          orbitalDescentRadicalHaar (E := F) B := by
      have hconj : relativeParabolicDiscriminant B F (x⁻¹ * m * x) = R := by
        simpa only [inv_inv] using relativeParabolicDiscriminant_conj B F x⁻¹ m
      rw [radicalConjugationPushforward F (n + 1) B (orbitalDescentRadicalHaar (E := F) B)
        (x⁻¹ * m * x) (hconj.symm ▸ hR), hconj]
    have hdesc := weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward
      B κ hκ m hreg hC hωG hωM μG μCG νG hνG μCM hmap νM hνM (NNReal.sqrt r)⁻¹ hpush f
    have hchar := kappaJacquetSlopeCharacter B hφ hκ hρ A hA hJ g 1 m
      (by simp [g]) (B.leviEmbedding E s) ⟨s, rfl⟩ a ha heq hlt hc hd
    simp only [map_one, inv_one, Units.val_one, one_mul] at hchar
    change c = (NNReal.sqrt (δ m : ℝ≥0) : ℂ) * d at hchar
    rw [kappaOrbitalIntegral, dite_eq_left hωG, leviKappaOrbitalIntegral, dite_eq_left hωM,
      hD, hchar, hdesc]
    have hscaleC : (r : ℂ) * (((NNReal.sqrt r)⁻¹ : ℝ≥0) : ℂ) *
        (NNReal.sqrt (δ m : ℝ≥0) : ℂ) = 1 := by
      exact_mod_cast (mul_assoc r (NNReal.sqrt r)⁻¹ (NNReal.sqrt (δ m : ℝ≥0))).trans hscale
    change _ = (μG.real (integralGL F (n + 1)) : ℂ) * (p : ℂ) * d * _
    simp only [NNReal.coe_mul, Complex.ofReal_mul]
    linear_combination
      ((μG.real (integralGL F (n + 1)) : ℂ) * (p : ℂ) * d *
        weightedOrbitalIntegral (leviKappaCharacter κ B) m hωM νM
          (kappaParabolicConstantTerm F B κ hκ f)) * hscaleC
  · rw [kappaOrbitalIntegral, dite_eq_right hωG, leviKappaOrbitalIntegral,
      dite_eq_right (hωG ∘ hiff.mpr), mul_zero, mul_zero]

end Weyl

end Langlands.BaseChange
