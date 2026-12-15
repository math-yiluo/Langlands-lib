import Langlands.Covering.KazhdanPatterson.KPRelativeUnitProduct
import Langlands.Covering.KazhdanPatterson.KPLeviScalarRelativeUnit
import Langlands.Covering.KazhdanPatterson.KPUnramifiedWeightShift
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.KTheory.MooreSymbol.LevelNeighbourhoods

/-! # Parabolic descent of determinant-weighted relative unit comparisons -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open BaseChange HarmonicAnalysis JacquetLanglands TraceFormula QuotientIntegration
open MeasureTheory MeasureTheory.Measure LocalField
open scoped Classical

attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology
attribute [local instance high] leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r)

local notation "G" => GeneralLinear r F
local notation "M" => B.Levi F
local notation "K" => standardMaximalCompact F r
local notation "J" => (leviIntegralCompacts F B : Set M)
local notation "ι" => B.leviEmbedding F
local notation "Δ" => kpWeylDiscriminantFactor

open GeneralLinear (determinant)
open ValuativeRel KTheory KTheory.MooreSymbol
open scoped NNReal
open private unitTest normalized_descent from Langlands.Covering.KazhdanPatterson.KPLeviScalarRelativeUnit
open private circle_model from Langlands.Covering.KazhdanPatterson.KPUnramifiedWeightShift

private theorem weighted_out {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (x : N) (S : Set N) (ω : N →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id N) x, ω c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N) x))) :
    weightedOrbitalIntegral ω x hω ν (S.indicator 1) =
      ∫ q, (ω q.out : ℂ) * (if q.out⁻¹ * x * q.out ∈ S then (1 : ℂ) else 0) ∂ν := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  conv_lhs => arg 5; rw [← Quotient.out_eq q]
  rw [weightedOrbitFunction_mk]
  rfl

open TwistedVanDijk in
set_option maxHeartbeats 1500000 in
private theorem weighted_descent (d : M) (hd : IsRegularSemisimple (ι d))
    (κ : Fˣ →* Circle) (hκ : Continuous κ) (hk : ∀ k ∈ K, κ (determinant k) = 1)
    (hωG : ∀ t ∈ glCentralizer (ι d), (κ.comp determinant) t = 1)
    (hωM : ∀ t ∈ twistedCentralizer (MonoidHom.id M) d, leviKappaCharacter κ B t = 1)
    (μG : Measure G) [μG.IsHaarMeasure] (hK : μG K = 1)
    (μA : Measure (twistedCentralizer (MonoidHom.id M) d)) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
    (μH : Measure (glCentralizer (ι d))) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (νA : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id M) d)))
    (νH : Measure (LeftQuotient (glCentralizer (ι d))))
    (hνA : IsCompatible _ (orbitalDescentLeviHaar F B) μA νA) (hνH : IsCompatible _ μG μH νH)
    (hMeasures : μA.map (fun x => ι x.val) = μH.map (fun x => x.val)) :
    (Δ (ι d) : ℂ) * (∫ q, (κ (determinant q.out) : ℂ) *
      (if q.out⁻¹ * ι d * q.out ∈ K then (1 : ℂ) else 0) ∂νH) =
    (Real.sqrt (residueNormalizedAbsoluteValue F (∏ i, weylDiscriminant (d i))) : ℂ) *
      (∫ q, (κ (determinant (ι q.out)) : ℂ) *
        (if q.out⁻¹ * d * q.out ∈ J then (1 : ℂ) else 0) ∂νA) := by
  let φ := unitTest F r
  let g := B.leviEmbedding F d
  have hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd
  let e := leviCentralizerEquiv B d hC
  have hmap : μA.map e = μH := by
    have hClosed : IsClosed (glCentralizer (ι d) : Set G) :=
      TraceFormula.isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
    apply hClosed.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    exact (Measure.map_map continuous_subtype_val.measurable e.continuous.measurable).trans
      hMeasures
  let c : ℝ≥0 := (NNReal.sqrt (residueAbsoluteNNReal F
    (relativeParabolicDiscriminant B F d)))⁻¹
  have hD : relativeParabolicDiscriminant B F d ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero B hd
  have hpush (a : M) : let x := a⁻¹ * d * a
      (orbitalDescentRadicalHaar (E := F) B).map
          (twistedRadicalFibre (1 : F ≃ₐ[F] F) B x) =
        (c * NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B x : ℝ≥0)) •
          orbitalDescentRadicalHaar (E := F) B := by
    let x := a⁻¹ * d * a
    have hx : relativeParabolicDiscriminant B F x = relativeParabolicDiscriminant B F d :=
      by simpa only [x, inv_inv] using relativeParabolicDiscriminant_conj B F a⁻¹ d
    have h := radicalConjugationPushforward F r B (orbitalDescentRadicalHaar (E := F) B) x
      (by rw [hx]; exact hD)
    rw [hx] at h
    exact h
  have h := weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward B κ hκ d hd
    hC hωG hωM μG μH νH hνH μA hmap νA hνA c hpush φ
  have hCT : kappaParabolicConstantTerm F B κ hκ φ =
      normalizedParabolicConstantTerm F B φ := by
    ext x
    rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
    have hh (k : standardMaximalCompact F r) : κ (determinant k.val) = 1 := hk _ k.property
    simp only [hh, Circle.coe_one, one_mul]
  have he : ⇑φ = (K : Set G).indicator 1 := rfl
  rw [hCT, measureReal_def, hK, ENNReal.toReal_one, Complex.ofReal_one, one_mul,
    normalizedParabolicConstantTerm_unit F B _ he, he, weighted_out, weighted_out] at h
  let D := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
    (relativeParabolicDiscriminant B F d))
  have hDpos : 0 < D := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hD)
  have hc : (c : ℂ) = (D : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact congrArg Complex.ofReal (by simp only [c, D, NNReal.coe_inv, Real.coe_sqrt]; rfl)
  rw [kpWeylDiscriminantFactor, weylDiscriminant_leviEmbedding B d (isRegularSemisimple_block B hd),
    map_mul, Real.sqrt_mul (apply_nonneg _ _), Complex.ofReal_mul, mul_assoc]
  apply congrArg (_ * ·)
  change (D : ℂ) * _ = _
  simp only [leviKappaCharacter, MonoidHom.comp_apply] at h
  exact (congrArg ((D : ℂ) * ·) h).trans (by
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hDpos.ne'), one_mul])

/-- Regular block diagonal pairs inherit the comparison with the product of the
block multipliers and the ambient Weyl factors. -/
def KPTameLeviRelativeUnit (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r) : Prop :=
  ∀ (g u : B.Levi F) (χ : Fˣ →* ℂˣ) [χ.ker.FiniteIndex],
    (∀ y : Fˣ, valuation F (y : F) = 1 → χ y = 1) →
    IsRegularSemisimple (B.leviEmbedding F g) → IsRegularSemisimple (B.leviEmbedding F u) →
    ∀ z : Fin B.length → ℂ,
      (∀ i, RelativeUnitComparison (standardMaximalCompact F (B.size i)) (g i) (u i)
        (χ.comp determinant) ((Δ (u i) : ℂ) * z i) (Δ (g i))) →
      RelativeUnitComparison (standardMaximalCompact F r) (B.leviEmbedding F g) (B.leviEmbedding F u)
        (χ.comp determinant) ((Δ (B.leviEmbedding F u) : ℂ) * ∏ i, z i) (Δ (B.leviEmbedding F g))

set_option maxHeartbeats 1200000 in
private theorem block_product (g u : M) (χ : Fˣ →* ℂˣ) (hg : IsRegularSemisimple (ι g))
    (z : Fin B.length → ℂ)
    (hc : ∀ i, RelativeUnitComparison (standardMaximalCompact F (B.size i)) (g i) (u i)
      (χ.comp determinant) ((Δ (u i) : ℂ) * z i) (Δ (g i))) :
    RelativeUnitComparison (Subgroup.pi Set.univ (fun i => standardMaximalCompact F (B.size i)))
      g u ((χ.comp determinant).comp (ι))
      ((Real.sqrt (residueNormalizedAbsoluteValue F (∏ i, weylDiscriminant (u i))) : ℂ) * ∏ i, z i)
      (Real.sqrt (residueNormalizedAbsoluteValue F (∏ i, weylDiscriminant (g i)))) := by
  let D (i : Fin B.length) := Subgroup.centralizer ({g i} : Set (GeneralLinear (B.size i) F))
  let : ∀ i, LocallyCompactSpace (D i) := fun i => (Set.isClosed_centralizer {g i}).locallyCompactSpace
  let μ (i : Fin B.length) : Measure (GeneralLinear (B.size i) F) := Measure.haar
  let : ∀ i, (μ i).IsHaarMeasure := fun _ => inferInstance
  let : ∀ i, (μ i).IsMulRightInvariant := fun i => generalLinear_haar_rightInvariant _ _ (μ i)
  let τ (i : Fin B.length) : Measure (D i) := Measure.haar
  let : ∀ i, (τ i).IsHaarMeasure := fun _ => inferInstance
  have hcomm (i : Fin B.length) : ∀ x y : D i, x * y = y * x := by
    intro x y
    apply Subtype.ext
    have hl (a : D i) : a.val ∈ glCentralizer (g i) := by
      rw [glCentralizer_eq_centralizer]
      exact a.property
    exact congrArg (fun t : glCentralizer (g i) => t.val) (glCentralizer_mul_comm (isRegularSemisimple_block B hg i)
      ⟨x.val, hl x⟩ ⟨y.val, hl y⟩)
  let : ∀ i, (τ i).IsMulRightInvariant := fun i => ⟨fun x => by
    have he : (· * x) = (x * ·) := funext fun y => hcomm i y x
    rw [he, map_mul_left_eq_self]⟩
  have hw (x : M) : ((χ.comp determinant).comp (ι)) x = ∏ i, χ (determinant (x i)) := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, determinant_leviEmbedding_eq_prod, map_prod]
    rfl
  have hp := RelativeUnitComparison.pi (fun i => standardMaximalCompact F (B.size i)) g u
    ((χ.comp determinant).comp (ι)) (fun _ => χ.comp determinant) hw
    (fun i => (Δ (u i) : ℂ) * z i) (fun i => (Δ (g i) : ℂ)) hc μ τ
  rw [Finset.prod_mul_distrib] at hp
  rw [map_prod, map_prod, Real.sqrt_prod _ (fun _ _ => apply_nonneg _ _),
    Real.sqrt_prod _ (fun _ _ => apply_nonneg _ _), Complex.ofReal_prod, Complex.ofReal_prod]
  exact hp

set_option maxHeartbeats 2600000 in
theorem kpTameLeviRelativeUnit : KPTameLeviRelativeUnit F B := by
  intro g u χ _ hχ hg hu z hc C hC' hC hω ν hν hright
  rw [← glCentralizer_eq_centralizer] at hC hC'
  subst hC
  let H := glCentralizer (ι u)
  let A := twistedCentralizer (MonoidHom.id M) u
  have hA' : A = twistedCentralizer (MonoidHom.id M) g := by
    ext x
    change x⁻¹ * u * x = u ↔ x⁻¹ * g * x = g
    have he : ι x ∈ glCentralizer (ι u) ↔ ι x ∈ glCentralizer (ι g) := by rw [hC']
    change (ι x)⁻¹ * ι u * ι x = ι u ↔ (ι x)⁻¹ * ι g * ι x = ι g at he
    simpa only [← map_inv, ← map_mul, (B.leviEmbedding_injective F).eq_iff] using he
  have hH : IsClosed (H : Set G) := TraceFormula.isClosed_twistedCentralizer (MonoidHom.id G) continuous_id _
  have hA : IsClosed (A : Set M) := TraceFormula.isClosed_twistedCentralizer (MonoidHom.id M) continuous_id _
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set M)
  let K₀ : TopologicalSpace.PositiveCompacts G := {
    carrier := K
    isCompact' := isCompact_standardMaximalCompact F r
    interior_nonempty' := by rw [(isOpen_standardMaximalCompact F r).interior_eq]; exact ⟨1, (K).one_mem⟩ }
  let μ : Measure G := Measure.haarMeasure K₀
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μ
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let β : Measure H := Measure.haar
  let : β.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure β
  let : β.IsMulRightInvariant := ⟨fun x => by
    have he : (· * x) = (x * ·) := funext fun y => glCentralizer_mul_comm hu y x
    rw [he, map_mul_left_eq_self]⟩
  let e := leviCentralizerEquiv B u (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B u hu)
  let α : Measure A := β.map e.symm
  let : α.IsHaarMeasure := e.symm.isHaarMeasure_map β
  let : α.IsMulRightInvariant := isMulRightInvariant_map e.symm β
  let : α.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure α
  have hmap : α.map (fun x : A => ι x.val) = β.map (fun x : H => x.val) := by
    have he : (fun x : A => ι x.val) = (fun x : H => x.val) ∘ e := by
      funext x; exact (leviCentralizerEquiv_apply_val B u _ x).symm
    have hm : Measurable (⇑e) := e.continuous.measurable
    have hm' : Measurable (⇑e.symm) := e.symm.continuous.measurable
    have hv : Measurable (fun x : H => x.val) := continuous_subtype_val.measurable
    rw [he, ← Measure.map_map hv hm]
    dsimp only [α]
    rw [Measure.map_map hm hm']
    simp
  let : (orbitalDescentLeviHaar F B).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨η, hη⟩ := compatibleMeasureExists A hA (orbitalDescentLeviHaar F B) α
  obtain ⟨ν₀, hν₀⟩ := compatibleMeasureExists H hH μ β
  have hμ : μ K = 1 := Measure.haarMeasure_self (K₀ := K₀)
  obtain ⟨κ, heq, hval⟩ := circle_model χ
  have hκ : Continuous κ := by
    apply continuous_of_continuousAt_one κ
    have ha : (fun _ : Fˣ => (1 : Circle)) =ᶠ[nhds 1] κ := by
      filter_upwards [unitLevel_mem_nhds (F := F) 1] with a ha
      have hv := valuation_eq_one_of_mem_unitLevel ha
      symm
      rw [← MonoidHom.mem_ker, heq, MonoidHom.mem_ker]
      apply hχ
      apply le_antisymm
      · rw [← (valuation F).vle_one_iff, (ClassFieldTheory.Local.discreteLocalValuation F).vle_one_iff]
        exact hv.le
      · rw [← not_lt, ← (valuation F).vlt_one_iff, (ClassFieldTheory.Local.discreteLocalValuation F).vlt_one_iff]
        exact hv.ge.not_gt
    exact continuousAt_const.congr ha
  have hk (k : G) (hk : k ∈ K) : κ (determinant k) = 1 := by
    rw [← MonoidHom.mem_ker, heq, MonoidHom.mem_ker]
    exact hχ _ ((mem_unitGroup_iff_valuation _).1 ((mem_unitGroup_iff_mem_ringOfIntegers _).2
      (determinant_mem_unitSubgroup _ hk)))
  have hw (x : G) (hx : x ∈ H) : (κ.comp determinant) x = 1 := by
    rw [MonoidHom.comp_apply, ← MonoidHom.mem_ker, heq, MonoidHom.mem_ker]
    exact hω x hx
  have hmem (x : M) (hx : x ∈ A) : ι x ∈ H := by
    change x⁻¹ * u * x = u at hx
    change (ι x)⁻¹ * ι u * ι x = ι u
    rw [← map_inv, ← map_mul, ← map_mul, hx]
  have h₀ := weighted_descent B u hu κ hκ hk hw (fun x hx => hw _ (hmem x hx))
    μ hμ α β η ν₀ hη hν₀ hmap
  simp only [hval] at h₀
  have h₁ := normalized_descent B g hg A H hA' hC' μ hμ α β η ν₀ hη hν₀ hmap
  have hp := block_product B g u χ hg z hc A (hA'.trans (twistedCentralizer_id _))
    (twistedCentralizer_id _) (fun x hx => hω _ (hmem x hx)) η hη.regular hη.right_invariant
  have hh := congrArg ((∏ i, z i) * ·) h₀
  conv_rhs at hh => rw [← mul_assoc, mul_comm (∏ i, z i)]
  have heq₀ := hh.trans (hp.trans h₁.symm)
  by_cases hzero : ν = 0
  · simp [hzero]
  let : ν.Regular := hν
  let : ν₀.Regular := hν₀.regular
  obtain ⟨a, ha, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH β ν ν₀
    hzero hν₀.nonzero hright hν₀.right_invariant
  simp only [MonoidHom.comp_apply, integral_smul_measure,
    ENNReal.toReal_ofReal ha.le, Complex.real_smul]
  rw [mul_left_comm _ (a : ℂ), mul_left_comm _ (a : ℂ), mul_comm _ (∏ i, z i), mul_assoc (∏ i, z i)]
  exact congrArg ((a : ℂ) * ·) heq₀

end Langlands.KazhdanPatterson
