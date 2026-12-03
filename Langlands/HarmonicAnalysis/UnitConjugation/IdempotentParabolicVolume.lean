import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicCartanVolume
import Langlands.HarmonicAnalysis.UnitConjugation.FiniteRegularCartanClasses
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetConull

/-! # Determinant-weighted parabolic volume -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Filter Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top)
open scoped ENNReal NNReal

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

omit [IsSemisimpleRing A] [CharZero F] [ProperSpace F] in
/-- The ambient regular locus is conull in the Levi if it meets the Levi. -/
theorem ambientRegular_ae_levi (x : Levi) (hx : (x : A) ∈ regularSet F A)
    (α : Measure Levi) [α.IsAddHaarMeasure] : ∀ᵐ (y : Levi) ∂α, (y : A) ∈ regularSet F A := by
  classical
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  let b := Module.finBasis F Levi
  let L : Levi →ₗ[F] Module.End F A :=
    (LieAlgebra.ad F A).toLinearMap.comp (Levi).val.toLinearMap
  let P := (LinearMap.polyCharpoly L b).coeff (lieAlgebraRank F A)
  let t := b.equivFun.toContinuousLinearEquiv
  have hη (y : Levi) : adjointEta F (y : A) = MvPolynomial.eval (t y) P := by
    change adjointEta F (y : A) = MvPolynomial.eval (b.repr y) P
    have h := LinearMap.polyCharpoly_coeff_eval L b y (lieAlgebraRank F A)
    simpa only [P, adjointEta, L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
      LieHom.coe_toLinearMap, adjointEndomorphism_eq_ad] using h.symm
  have hP : P ≠ 0 := fun h => hx (by rw [hη, h, map_zero])
  let μF : Measure F := Measure.addHaar
  let ν := Measure.pi fun _ : Fin (finrank F Levi) => μF
  let α' := ν.map t.symm
  have : μF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  have : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : α'.IsAddHaarMeasure := t.symm.isAddHaarMeasure_map ν
  have hAC : α ≪ α' := by
    rw [Measure.isAddLeftInvariant_eq_smul α α']
    exact Measure.smul_absolutelyContinuous
  apply hAC.ae_le
  have hW := ((isOpen_regularSet F A).preimage (continuous_subtype_val : Continuous ((↑) : Levi → A)))
  apply (ae_map_iff t.symm.continuous.measurable.aemeasurable hW.measurableSet).2
  filter_upwards [Langlands.Analysis.ae_eval_ne_zero μF (finrank F Levi) P hP] with z hz
  change adjointEta F (t.symm z).val ≠ 0
  rwa [hη, t.apply_symm_apply]

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace (Subalgebra.centralizer F
  (Set.singleton e))ˣ] [BorelSpace (Subalgebra.centralizer F (Set.singleton e))ˣ]

local notation "CM(" x ")" => Subalgebra.centralizer F (Set.singleton x)

/-- The parabolic pushforward with upper determinant weight is dominated by
ambient additive Haar measure on the entire algebra. -/
def IdempotentParabolicVolumeStatement (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (μG : Measure Aˣ) (μM : Measure Leviˣ) (α : Measure Levi) (β : Measure A)
    (υ : Measure Upper) : Prop :=
  have := ‹IsSemisimpleRing A›
  have := ‹ProperSpace F›
  have := ‹IsModuleTopology F A›
  have := ‹BorelSpace A›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace Leviˣ›
  have := ‹CharZero F›
  μG.IsHaarMeasure → μM.IsHaarMeasure → α.IsAddHaarMeasure → β.IsAddHaarMeasure →
  υ.IsAddHaarMeasure → IsCompact (K : Set Aˣ) →
  (∀ g : Aˣ, ∃ p ∈ parabolicUnits F he, ∃ k ∈ K, g = p * k) →
  (∃ x : Levi, (x : A) ∈ regularSet F A) →
  ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : A → ℝ≥0∞, Measurable f →
    let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
    (∫⁻ p, upperAdjointModulus F p.1 * f (parabolicConjugationPoint F K p)
      ∂α.prod (υ.prod μK)) ≤ c * ∫⁻ a, f a ∂β

set_option maxHeartbeats 1300000 in
theorem idempotentParabolicVolume (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (μG : Measure Aˣ) (μM : Measure Leviˣ) (α : Measure Levi) (β : Measure A)
    (υ : Measure Upper) : IdempotentParabolicVolumeStatement F he K μG μM α β υ := by
  classical
  intro hμG hμM hα hβ hυ hK hfac hex
  obtain ⟨X, hX⟩ := hex
  let : IsSemisimpleRing Levi := isSemisimpleRing_centralizer F he
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μG K.isOpen.isOpenEmbedding_subtypeVal
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  have : SecondCountableTopology Aˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).isEmbedding.secondCountableTopology
  have : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  let W := (Subtype.val : Levi → A) ⁻¹' regularSet F A
  have hW : MeasurableSet W := ((isOpen_regularSet F A).preimage continuous_subtype_val).measurableSet
  have hWa : ∀ᵐ y ∂α, y ∈ W := ambientRegular_ae_levi F X hX α
  obtain ⟨T, hReg, hCover⟩ := finiteRegularCartanClasses F Levi
  let I := {a : T // ∃ y : Levi, y ∈ W ∧ y ∈ CM(a.val)}
  let : Fintype I := Fintype.ofFinite I
  choose x hx hxT using fun i : I => i.property
  let hC (i : I) := (regularCentralizerStructure F Levi (x i)
    (mem_regularSet_centralizer he (x i) (hx i))).2.2.1
  let S (i : I) := cartanOrbitalPoint F (x i) (hC i) '' {p | (p.2 : Levi) ∈ regularSet F Levi}
  have hWS : W ⊆ ⋃ i, S i := by
    intro y hy
    obtain ⟨a, ⟨ha, g, hg⟩, _⟩ := hCover y (mem_regularSet_centralizer he y hy)
    let z : Levi := (g : Levi) * y * ((g⁻¹ : Leviˣ) : Levi)
    let j : Leviˣ →* Aˣ := Units.map (Levi).val.toMonoidHom
    have hz : z ∈ W := (conj_mem_regularSet_iff F (j g) (y : A)).mpr hy
    have hzT : z ∈ CM(a) := (mem_centralizer_singleton_iff F).mpr hg.eq
    let i : I := ⟨⟨a,ha⟩,z,hz,hzT⟩
    have hEq : CM(a) = CM(x i) := centralizer_eq_of_commuting_regular (hReg a ha)
      (mem_regularSet_centralizer he _ (hx i)) ((mem_centralizer_singleton_iff F).mp (hxT i))
    let p : CM(x i) := ⟨z,hEq ▸ hzT⟩
    apply mem_iUnion.mpr
    refine ⟨i, ⟨(leftQuotientMap (conjugationCentralizer (x i)) g,p),
      mem_regularSet_centralizer he z hz, ?_⟩⟩
    rw [cartanOrbitalPoint_mk]
    change ((g⁻¹ : Leviˣ) : Levi) * ((g : Levi) * y * ((g⁻¹ : Leviˣ) : Levi)) * (g : Levi) = y
    calc
      _ = ((g⁻¹ : Leviˣ).val * g.val) * y * ((g⁻¹ : Leviˣ).val * g.val) := by noncomm_ring
      _ = y := by rw [Units.inv_mul, one_mul, mul_one]
  choose C hCfin hBound using fun i : I =>
    idempotentParabolicCartanVolume F he K μG μM α β υ hμG hμM hα hβ hυ hK hfac
      (x i) (hx i) (hC i)
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.mpr (fun i _ => hCfin i), fun f hf => ?_⟩
  let Φ := parabolicConjugationPoint F (e := e) K
  have hΦ : Measurable Φ := (continuous_parabolicConjugationPoint F K).measurable
  let G (y : Levi) := upperAdjointModulus F y * ∫⁻ s, f (Φ (y,s)) ∂υ.prod μK
  let D := W.indicator G
  have hprod : Measurable fun p : Levi × (Upper × K) => upperAdjointModulus F p.1 * f (Φ p) :=
    ((measurable_upperAdjointModulus F).comp measurable_fst).mul (hf.comp hΦ)
  have hG : G =ᵐ[α] D := hWa.mono fun y hy => (indicator_of_mem hy _).symm
  have hZ : W.indicator D = D := by
    funext y
    by_cases hy : y ∈ W <;> simp [D,hy]
  calc
    (∫⁻ p, upperAdjointModulus F p.1 * f (Φ p) ∂α.prod (υ.prod μK)) = ∫⁻ y, G y ∂α := by
      calc
        _ = ∫⁻ y, ∫⁻ s, upperAdjointModulus F y * f (Φ (y,s)) ∂υ.prod μK ∂α :=
          lintegral_prod _ hprod.aemeasurable
        _ = _ := by
          apply lintegral_congr
          intro y
          have h : Measurable fun s => f (Φ (y,s)) :=
            (hf.comp hΦ).comp (measurable_const.prodMk measurable_id)
          exact lintegral_const_mul _ h
    _ = ∫⁻ y in W, D y ∂α := by
      rw [← lintegral_indicator hW, hZ]
      exact lintegral_congr_ae hG
    _ ≤ ∫⁻ y in ⋃ i, S i, D y ∂α :=
      lintegral_mono' (Measure.restrict_mono hWS le_rfl) le_rfl
    _ ≤ ∑' i, ∫⁻ y in S i, D y ∂α := lintegral_iUnion_le _ _
    _ ≤ (∑ i, C i) * (∫⁻ a, f a ∂β) := by
      rw [tsum_fintype, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => hBound i f hf)

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
