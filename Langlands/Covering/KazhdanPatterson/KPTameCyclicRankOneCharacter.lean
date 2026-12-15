import Langlands.Covering.KazhdanPatterson.KPTameCyclicHigherRank
import Langlands.Covering.KazhdanPatterson.KPTameCyclicUnitTraceUnique
import Langlands.BaseChange.CyclicInductionRankOneStabilization

/-! # The character governing cyclic unit matching in rank one -/

noncomputable section
namespace Langlands.KazhdanPatterson
open BaseChange GeneralLinear MeasureTheory HarmonicAnalysis ValuativeRel JacquetLanglands
open GeneralLinearGroup (integralSubgroup)
open Langlands.QuotientIntegration Langlands.TraceFormula Plancherel Filter _root_.Topology
open scoped Classical
open private isRegularSemisimple_rankOne from Langlands.BaseChange.RankOneSigmaLiftNorm
open private det_mem_unitGroup_of_mem_integral from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

/-- Once matching holds at a single regular unit, matching at the other regular
    units is characterized by equality of one multiplicative character. -/
def KPTameCyclicRankOneCharacter : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    [ValuativeExtension F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (d : ℕ), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ e₀ = (-1) ^ (1 * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (1 * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear 1 E)) [μH.IsHaarMeasure],
    ∀ δ : GeneralLinear 1 E, δ ∈ integralSubgroup (Fin 1) (valuation E).integer →
      IsRegularSemisimple (restrictionEmbedding b 1 δ) →
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction δ →
    ∃ χ : GeneralLinear 1 E →* ℂˣ,
      ∀ x : GeneralLinear 1 E, x ∈ integralSubgroup (Fin 1) (valuation E).integer →
        IsRegularSemisimple (restrictionEmbedding b 1 x) →
        (KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction x ↔ χ x = χ δ)

set_option maxHeartbeats 3500000 in
theorem kpTameCyclicRankOneCharacter : KPTameCyclicRankOneCharacter := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ _ _ σ d hσ κ hκ hker b e₀ he₀ heig μG _ μH _ δ hδK hδ hmatch
  let H := GeneralLinear 1 E
  let φ := kpUnitTest F (1 * d)
  have hφ : ⇑φ = kpIntegralUnitFunction := funext kpUnitTest_apply
  obtain ⟨U,g,hU,hmono,he,_,hzero,hin,ht⟩ := cyclicInductionTransferApproximation.{0,0,0,0}
    F E σ d 1 hσ κ hker b e₀ he₀ heig δ hδ μG μH φ 0
  have hr (j x) (hx : x ∈ U j) : IsRegularSemisimple (restrictionEmbedding b 1 x) :=
    show x ∈ {x | IsRegularSemisimple (restrictionEmbedding b 1 x)} from
      he ▸ Set.mem_iUnion.mpr ⟨j,hx⟩
  have hval (j x) (hx : x ∈ U j) (μT : Measure (glCentralizer x)) [μT.IsHaarMeasure]
      [μT.IsMulRightInvariant] (μT' : Measure (glCentralizer (restrictionEmbedding b 1 x)))
      [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant] (ν : Measure (LeftQuotient (glCentralizer x)))
      (ν' : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b 1 x))))
      (hν : IsCompatible (glCentralizer x) μH μT ν)
      (hν' : IsCompatible (glCentralizer (restrictionEmbedding b 1 x)) μG μT' ν')
      (heq : Measure.map (fun t : glCentralizer x => restrictionEmbedding b 1 (t : H)) μT =
        Measure.map (fun t : glCentralizer (restrictionEmbedding b 1 x) => (t : GeneralLinear (1*d) F)) μT') :
      ν.real Set.univ • g j x = inductionTransferFactor b κ σ e₀ x *
        kappaOrbitalIntegral κ (restrictionEmbedding b 1 x) ν' kpIntegralUnitFunction := by
    have h := hin j x hx μT μT' ν ν' hν hν' heq
    rw [rankOne_orbital_value, hφ, rankOne_orbital_value, show (0 : SchwartzBruhat H) x = 0 from rfl,
      smul_zero, sub_zero] at h
    exact h
  have hstab (k x) (hx : x ∈ U k) : ∀ᶠ y in 𝓝 x, ∀ j ≥ k, g j y = g k y := by
    filter_upwards [(hU k).isOpen.mem_nhds hx] with y hy
    intro j hj
    obtain ⟨μT,_,_,ν,hν⟩ := exists_regular_orbital_measures E 1 μH y (isRegularSemisimple_rankOne y)
    obtain ⟨μT',_,_,ν',hν',heq⟩ := exists_restrictionCentralizer_measures b μG y (hr k y hy) μT
    apply smul_right_injective ℂ (rankOne_orbital_mass_ne_zero μH y μT ν hν)
    dsimp only
    rw [hval j y (hmono hj hy) μT μT' ν ν' hν hν' heq, hval k y hy μT μT' ν ν' hν hν' heq]
  have hm (j x) (hx : x ∈ U j) :
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction x ↔
        g j x = kpIntegralUnitFunction x := by
    constructor
    · intro h
      obtain ⟨μT,_,_,ν,hν⟩ := exists_regular_orbital_measures E 1 μH x (isRegularSemisimple_rankOne x)
      obtain ⟨μT',_,_,ν',hν',heq⟩ := exists_restrictionCentralizer_measures b μG x (hr j x hx) μT
      apply smul_right_injective ℂ (rankOne_orbital_mass_ne_zero μH x μT ν hν)
      dsimp only
      rw [hval j x hx μT μT' ν ν' hν hν' heq, h μT μT' ν ν' hν hν' heq, rankOne_orbital_value]
    intro h μT _ _ μT' _ _ ν ν' hν hν' heq
    rw [← hval j x hx μT μT' ν ν' hν hν' heq, rankOne_orbital_value, h]
  have hsupport (j x) (h : (determinantOrder E 1 x).toAdd ≠ 0) : g j x = 0 := by
    by_cases hx : x ∈ U j
    · rw [(hm j x hx).mp (kpUnit_match_off_zero σ hσ κ b e₀ μG μH x h), kpIntegralUnitFunction,
        ite_eq_right]
      intro hk
      exact h ((kpUnit_order_zero_iff x).mpr ((Valuation.mem_unitGroup_iff _ _ _).mp
        (det_mem_unitGroup_of_mem_integral hk)))
    obtain ⟨μT,_,_,ν,hν⟩ := exists_regular_orbital_measures E 1 μH x (isRegularSemisimple_rankOne x)
    have hz := hzero j x hx μT ν hν
    rw [rankOne_orbital_value, smul_eq_zero] at hz
    exact hz.resolve_left (rankOne_orbital_mass_ne_zero μH x μT ν hν)
  let P {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) (hτ : IsSquareIntegrable τ) :=
    Tendsto (fun j => Character.distribution μH τ hτ.isAdmissible (g j)) atTop (𝓝 0)
  have hchar : ∃ χ : H →* ℂˣ, ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ H W) (hτ : IsSquareIntegrable τ), τ.IsIrreducible →
      P τ hτ ∨ ∀ a : H, (determinantOrder E 1 a).toAdd = 0 → ∀ v, τ a v = (χ a : ℂ) • v := by
    by_cases h : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W)
        (hτ : IsSquareIntegrable τ), τ.IsIrreducible → P τ hτ
    · exact ⟨1, fun τ hτ hi => Or.inl (h τ hτ hi)⟩
    push Not at h
    obtain ⟨W,_,_,τ,hτ,hi,hn⟩ := h
    obtain ⟨χ,hχ⟩ := rankOne_squareIntegrable_character hτ
    refine ⟨χ, ?_⟩
    intro W' _ _ τ' hτ' hi'
    by_cases hn' : P τ' hτ'
    · exact Or.inl hn'
    right
    intro a ha
    obtain ⟨V,_,_,π,hπ,A,c,hπi,_,hgen,hl⟩ := cyclicInductionDiscreteSeriesLift.{0,0,0,0}
      F E σ d 1 hσ Nat.one_pos κ hκ hker b e₀ he₀ heig W τ hi hτ
    obtain ⟨V',_,_,π',hπ',A',c',hπi',_,hgen',hl'⟩ := cyclicInductionDiscreteSeriesLift.{0,0,0,0}
      F E σ d 1 hσ Nat.one_pos κ hκ hker b e₀ he₀ heig W' τ' hi' hτ'
    have hne : twistedDistribution μG π hπ A φ ≠ 0 := by
      intro hz
      have hlm := ht hπi hl hi
      rw [hz, map_zero, mul_zero, sub_zero] at hlm
      apply hn
      simpa only [inv_mul_cancel_left₀ hl.1, mul_zero] using hlm.const_mul c⁻¹
    have hne' : twistedDistribution μG π' hπ' A' φ ≠ 0 := by
      intro hz
      have hlm := ht hπi' hl' hi'
      rw [hz, map_zero, mul_zero, sub_zero] at hlm
      apply hn'
      simpa only [inv_mul_cancel_left₀ hl'.1, mul_zero] using hlm.const_mul c'⁻¹
    obtain ⟨z,hz,hz'⟩ := kpTameCyclicUnitTraceUnique F E σ d hσ κ hκ hker b e₀ he₀ heig
      W τ V π hπ A c hi hτ hπi hgen hl W' τ' V' π' hπ' A' c' hi' hτ' hπi' hgen' hl'
      μG φ kpUnitTest_apply hne hne' a ha
    have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) τ.asModule
    obtain ⟨v,hv⟩ := exists_ne (0 : W)
    rw [show (χ a : ℂ) = z from smul_left_injective ℂ hv ((hχ a v).symm.trans (hz v))]
    exact hz'
  obtain ⟨χ,hχ⟩ := hchar
  refine ⟨χ, ?_⟩
  intro x hxK hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show δ ∈ ⋃ j, U j by rw [he]; exact hδ)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, U j by rw [he]; exact hx)
  let k := max i j
  have hk : x ∈ U k := hmono (le_max_left _ _) hi
  have hk' : δ ∈ U k := hmono (le_max_right _ _) hj
  have hd : (determinantOrder E 1 δ).toAdd = 0 := (kpUnit_order_zero_iff δ).mpr
    ((Valuation.mem_unitGroup_iff _ _ _).mp (det_mem_unitGroup_of_mem_integral hδK))
  let a := x * δ⁻¹
  have ha : (determinantOrder E 1 a).toAdd = 0 := (kpUnit_order_zero_iff a).mpr
    ((Valuation.mem_unitGroup_iff _ _ _).mp (det_mem_unitGroup_of_mem_integral
      (Subgroup.mul_mem _ hxK (Subgroup.inv_mem _ hδK))))
  have had : a * δ = x := inv_mul_cancel_right x δ
  have hmul := cyclicInductionRankOneStabilization.{0,0} E μH g hsupport a ha (χ a⁻¹ : ℂ)
    (fun τ hτ hi => (hχ τ hτ hi).imp_right fun h => h _ (by
      rw [map_inv, toAdd_inv, ha, neg_zero])) δ hd k (hstab k δ hk')
      (by rw [had]; exact hstab k x hk)
  rw [had, (hm k δ hk').mp hmatch, kpIntegralUnitFunction, ite_eq_left hδK, mul_one] at hmul
  rw [hm k x hk, kpIntegralUnitFunction, ite_eq_left hxK, hmul, ← Units.val_one (α := ℂ),
    Units.val_inj, map_inv, inv_eq_one, show χ a = χ x * (χ δ)⁻¹ by
      exact (map_mul χ x δ⁻¹).trans (congrArg (χ x * ·) (map_inv χ δ)),
    mul_inv_eq_one]

end Langlands.KazhdanPatterson
