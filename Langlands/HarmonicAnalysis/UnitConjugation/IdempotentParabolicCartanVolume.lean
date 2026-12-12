import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicDiscriminant
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanWeylFormula
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Cartan volume comparison for idempotent parabolics -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top absE_units)
open scoped ENNReal NNReal

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

/-- Conjugate the sum of a Levi and an upper-corner coordinate by the inverse
compact coordinate. -/
def parabolicConjugationPoint (K : OpenSubgroup Aˣ) (p : Levi × (Upper × K)) : A :=
  ((p.2.2.val⁻¹ : Aˣ) : A) * ((p.1 : A) + (p.2.1 : A)) * (p.2.2.val : A)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] [IsModuleTopology F A]
  [MeasurableSpace A] [BorelSpace A] in
theorem continuous_parabolicConjugationPoint (K : OpenSubgroup Aˣ) :
    Continuous (parabolicConjugationPoint (e := e) F K) := by
  have hk : Continuous fun p : Levi × (Upper × K) => p.2.2.val :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact ((Units.continuous_coe_inv.comp hk).mul ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).mul
    (Units.continuous_val.comp hk)

/-- The upper-corner Jacobian at the Levi coordinate, in Haar normalization. -/
def upperAdjointModulus (y : Levi) : ℝ≥0∞ := absE (upperCornerAdjoint F y).det

omit [IsSemisimpleRing A] [CharZero F] [IsModuleTopology F A] [ProperSpace F] in
theorem measurable_upperAdjointModulus : Measurable (upperAdjointModulus (e := e) F) := by
  let b := Module.finBasis F Upper
  let L (y : Levi) := LinearMap.toMatrix b b (upperCornerAdjoint F y)
  have hL : Continuous L := by
    apply continuous_matrix
    intro i j
    simp only [L, LinearMap.toMatrix_apply]
    apply (b.coord i).toContinuousLinearMap.continuous.comp
    apply Continuous.subtype_mk
    change Continuous fun y : Levi => (upperCornerAdjoint F y (b j) : A)
    simp only [upperCornerAdjoint_apply]
    exact (continuous_subtype_val.mul continuous_const).sub (continuous_const.mul continuous_subtype_val)
  have hdet : Continuous fun y : Levi => (upperCornerAdjoint F y).det := by
    simp only [← LinearMap.det_toMatrix b]
    exact hL.matrix_det
  have hr : Continuous fun y : Levi => (upperAdjointModulus F y).toReal := by
    simp only [upperAdjointModulus, absE_toReal_eq_residueNormalizedAbsoluteValue]
    exact (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp hdet
  have hEq : upperAdjointModulus (e := e) F = fun y => ENNReal.ofReal (upperAdjointModulus F y).toReal :=
    funext fun _ => (ENNReal.ofReal_toReal (absE_ne_top _)).symm
  exact hEq ▸ hr.measurable.ennreal_ofReal

omit [IsSemisimpleRing A] [CharZero F] [ProperSpace F] in
theorem map_upperCornerAdjoint_addHaar (he : IsIdempotentElem e) (y : Levi)
    (hy : (y : A) ∈ regularSet F A) (ν : Measure Upper) [ν.IsAddHaarMeasure] :
    ν.map (upperCornerAdjoint F y) = (upperAdjointModulus F y)⁻¹ • ν := by
  let E := LinearEquiv.ofBijective (upperCornerAdjoint F y)
    (upperCornerAdjoint_bijective_of_mem_regularSet F he y hy)
  have : IsModuleTopology F Upper := isModuleTopology_submodule _
  have hdet : (LinearEquiv.det E : F) = (upperCornerAdjoint F y).det := LinearEquiv.coe_det E
  rw [show (upperCornerAdjoint F y : Upper → Upper) = E from rfl, map_linearEquiv_addHaar,
    upperAdjointModulus, ← hdet, absE_units, ← ENNReal.coe_inv distribHaarChar_pos.ne']
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] in
theorem parabolicConjugationPoint_eta (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (p : Levi × (Upper × K)) (hp : (p.1 : A) ∈ regularSet F A) :
    adjointEta F (parabolicConjugationPoint F K p) = adjointEta F (p.1 : A) := by
  obtain ⟨z, hz⟩ := (upperCornerAdjoint_bijective_of_mem_regularSet F he p.1 hp).surjective p.2.1
  have hz' : (((upperCornerUnit F he z)⁻¹ : Aˣ) : A) * (p.1 : A) *
      (upperCornerUnit F he z : A) = (p.1 : A) + (p.2.1 : A) := by
    rw [upperCornerUnit_inv_conj, ← hz, upperCornerAdjoint_apply]
  unfold parabolicConjugationPoint
  rw [← hz']
  let u := upperCornerUnit F he z
  have hk := adjointEta_conj F (p.2.2.val⁻¹)
    (((u⁻¹ : Aˣ) : A) * (p.1 : A) * (u : A))
  have hu := adjointEta_conj F u⁻¹ (p.1 : A)
  simp only [inv_inv] at hk hu
  exact hk.trans hu

section Weyl

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace (Subalgebra.centralizer F
  (Set.singleton e))ˣ] [BorelSpace (Subalgebra.centralizer F (Set.singleton e))ˣ]

local notation "CM(" x ")" => Subalgebra.centralizer F (Set.singleton x)
local notation "CA(" x ")" => Subalgebra.centralizer F (Set.singleton (x : A))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace Leviˣ] [BorelSpace Leviˣ] in
private def cartanInclusion (he : IsIdempotentElem e) (x : Levi) (hx : (x : A) ∈ regularSet F A) :
    CM(x) ≃ₗ[F] CA(x) where
  toFun t := ⟨t.val.val, (mem_centralizer_singleton_iff F).mpr
    (congrArg Subtype.val ((mem_centralizer_singleton_iff F).mp t.property))⟩
  invFun t := ⟨⟨t, centralizer_le_of_mem_regularSet he x hx t.property⟩,
    (mem_centralizer_singleton_iff F).mpr
      (Subtype.ext ((mem_centralizer_singleton_iff F).mp t.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On one Levi Cartan saturation with an ambient-regular representative, the pushforward
weighted by the upper determinant is dominated by ambient additive Haar measure. -/
def IdempotentParabolicCartanVolumeStatement (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (μG : Measure Aˣ) (μM : Measure Leviˣ) (α : Measure Levi) (β : Measure A)
    (υ : Measure Upper) : Prop :=
  have := ‹CharZero F›;
  have := ‹IsSemisimpleRing A›
  have := ‹ProperSpace F›
  have := ‹IsModuleTopology F A›
  have := ‹BorelSpace A›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace Leviˣ›
  μG.IsHaarMeasure → μM.IsHaarMeasure → α.IsAddHaarMeasure → β.IsAddHaarMeasure →
  υ.IsAddHaarMeasure → IsCompact (K : Set Aˣ) →
  (∀ g : Aˣ, ∃ p ∈ parabolicUnits F he, ∃ k ∈ K, g = p * k) →
  ∀ (x : Levi), (x : A) ∈ regularSet F A →
    ∀ (hC : ∀ a b : CM(x), a * b = b * a),
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : A → ℝ≥0∞, Measurable f →
      let U := cartanOrbitalPoint F x hC '' {p | (p.2 : Levi) ∈ regularSet F Levi}
      let W := (Subtype.val : Levi → A) ⁻¹' regularSet F A
      let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
      (∫⁻ y in U, W.indicator (fun y => upperAdjointModulus F y *
        ∫⁻ p, f (parabolicConjugationPoint F K (y,p)) ∂υ.prod μK) y ∂α) ≤ c * ∫⁻ a, f a ∂β

set_option maxHeartbeats 4000000 in
theorem idempotentParabolicCartanVolume (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (μG : Measure Aˣ) (μM : Measure Leviˣ) (α : Measure Levi) (β : Measure A)
    (υ : Measure Upper) : IdempotentParabolicCartanVolumeStatement F he K μG μM α β υ := by
  classical
  intro hμG hμM hα hβ hυ hK hfac x hx hC
  let : IsSemisimpleRing Levi := isSemisimpleRing_centralizer F he
  let : IsModuleTopology F Levi := isModuleTopology_submodule (Levi).toSubmodule
  let : IsModuleTopology F CM(x) := isModuleTopology_submodule (CM(x)).toSubmodule
  let : IsModuleTopology F CA(x) := isModuleTopology_submodule (CA(x)).toSubmodule
  have hLeviReg := mem_regularSet_centralizer he x hx
  let H := conjugationCentralizer (x : A)
  let J := conjugationCentralizer x
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : MeasurableSpace (LeftQuotient J) := borel _
  have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  have : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  have hH : IsClosed (H : Set Aˣ) := by
    change IsClosed {g : Aˣ | g ∈ conjugationCentralizer (x : A)}
    simp only [mem_conjugationCentralizer_iff]
    exact isClosed_eq (Units.continuous_val.mul_const _) (continuous_const.mul Units.continuous_val)
  have hJ : IsClosed (J : Set Leviˣ) := by
    change IsClosed {g : Leviˣ | g ∈ conjugationCentralizer x}
    simp only [mem_conjugationCentralizer_iff]
    exact isClosed_eq (Units.continuous_val.mul_const _) (continuous_const.mul Units.continuous_val)
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  have : ProperSpace CM(x) := FiniteDimensional.proper F _
  have hValA := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hValM := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Levi)
  have : LocallyCompactSpace Aˣ := hValA.locallyCompactSpace
  have : LocallyCompactSpace Leviˣ := hValM.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hValA.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Leviˣ := hValM.isEmbedding.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace Aˣ := hValA.isEmbedding.isInducing.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace Leviˣ := hValM.isEmbedding.isInducing.pseudoMetrizableSpace
  have : LocallyCompactSpace J := hJ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology J := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (LeftQuotient H) := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : SecondCountableTopology (LeftQuotient J) := (leftQuotient_isOpenQuotientMap J).secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : LocallyCompactSpace (LeftQuotient J) := leftQuotient_locallyCompactSpace J
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  have : T2Space (LeftQuotient J) := leftQuotient_t2Space J hJ
  have : μG.IsMulRightInvariant :=
    pairingUnitHaarUnimodularity F A _ μG isInvariantPairing_traceFormPairing
  have : μM.IsMulRightInvariant :=
    pairingUnitHaarUnimodularity F Levi _ μM isInvariantPairing_traceFormPairing
  let μH : Measure H := Measure.haar
  have : μH.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure H).IsHaarMeasure
  have hCA := (regularCentralizerStructure F A (x : A) hx).2.2.1
  have hComm (a b : H) : a * b = b * a := by
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val (hCA
      ⟨a.val.val, (mem_centralizer_singleton_iff F).mpr
        ((mem_conjugationCentralizer_iff (x : A) a.val).mp a.property).symm⟩
      ⟨b.val.val, (mem_centralizer_singleton_iff F).mpr
        ((mem_conjugationCentralizer_iff (x : A) b.val).mp b.property).symm⟩)
  have : μH.IsMulRightInvariant := ⟨fun g => by
    rw [show (fun h : H => h * g) = (fun h : H => g * h) from funext (fun h => hComm h g)]
    exact map_mul_left_eq_self μH g⟩
  let E := conjugationCentralizerEquiv he x hx
  let μJ := μH.map E.symm
  have : μJ.IsHaarMeasure := E.symm.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E.symm μH
  have hE : MeasurePreserving E μJ μH := by
    have hEm : Measurable (E : J → H) := E.continuous.measurable
    have hEs : Measurable (E.symm : H → J) := E.symm.continuous.measurable
    refine ⟨hEm, ?_⟩
    change (μH.map E.symm).map E = μH
    rw [Measure.map_map hEm hEs,
      show (E : J → H) ∘ E.symm = id from funext E.apply_symm_apply, Measure.map_id]
  obtain ⟨σ, hσ⟩ := compatibleMeasureExists J hJ μM μJ
  obtain ⟨τ, hτ⟩ := compatibleMeasureExists H hH μG μH
  have : σ.Regular := hσ.regular
  have : τ.Regular := hτ.regular
  let t := cartanInclusion F he x hx
  let m : Measure CM(x) := Measure.addHaar
  have : m.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure CM(x)).IsAddHaarMeasure
  let n := m.map t
  have : n.IsAddHaarMeasure := t.toContinuousLinearEquiv.isAddHaarMeasure_map m
  let U := cartanOrbitalPoint F x hC '' {p | (p.2 : Levi) ∈ regularSet F Levi}
  let W := (Subtype.val : Levi → A) ⁻¹' regularSet F A
  have hW : MeasurableSet W := ((isOpen_regularSet F A).preimage continuous_subtype_val).measurableSet
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μG K.isOpen.isOpenEmbedding_subtypeVal
  have : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  let P := parabolicConjugationPoint F (e := e) K
  have hP : Measurable P := (continuous_parabolicConjugationPoint F K).measurable
  obtain ⟨cM, hcM₀, hcM, hWeylM⟩ := lintegral_cartanOrbitalPoint F Levi hLeviReg hC μM μJ σ hσ m α
  obtain ⟨cA, _, hcA, hWeylA⟩ := lintegral_cartanOrbitalPoint F A hx hCA μG μH τ hτ n β
  obtain ⟨c₀, _, hc₀, hc⟩ := idempotentParabolicHaarFactorization F he K hK hfac μG μM υ
  let j : Leviˣ →* Aˣ := Units.map (Levi).val.toMonoidHom
  have hj : Continuous j := continuous_subtype_val.units_map _
  let k (p : Upper × K) := upperCornerUnit F he p.1 * p.2.val
  have hk : Continuous k := ((Units.continuous_iff.mpr
    ⟨continuous_const.add continuous_subtype_val, continuous_const.sub continuous_subtype_val⟩ :
    Continuous (upperCornerUnit F he)).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  let Γ := quotientFactorizationProductMap H J j E.toMulEquiv
    (conjugationCentralizerEquiv_apply_val he x hx) k
  have hΓ : Measurable Γ := (continuous_quotientFactorizationProductMap _ _ _ _ _ _ hj hk).measurable
  obtain ⟨r, _, hr, _⟩ := exists_continuous_isNormalizingFunction H hH μH
  have hΓmap : (σ.prod (υ.prod μK)).map Γ = c₀ • τ :=
    hτ.map_quotientFactorizationProduct H J j E.toMulEquiv
      (conjugationCentralizerEquiv_apply_val he x hx) k hH hJ hj hk hE hσ
      (υ.prod μK) c₀ hc _ hr
  let pM := cartanOrbitalPoint F x hC
  let pA := cartanOrbitalPoint F (x : A) hCA
  have hPA := (continuous_cartanOrbitalPoint F (x : A) hCA).measurable
  have hMaps (q : LeftQuotient J) (p : Upper × K) (z : CM(x)) :
      pA (Γ (q,p), t z) = P (pM (q,z), (upperCornerAdjoint F (pM (q,z)) p.1, p.2)) := by
    induction q using Quotient.inductionOn with
    | h a =>
      change pA (Γ (leftQuotientMap J a, p), t z) = _
      simp only [Γ, pA, pM, quotientFactorizationProductMap_mk]
      let y : Levi := (a⁻¹ : Leviˣ).val * z.val * a.val
      let u := upperCornerUnit F he p.1
      let g := p.2.val
      have hy : (y : A) = ((j a)⁻¹ : Aˣ).val * (z.val : A) * (j a).val := rfl
      change ((((j a) * (u * g))⁻¹ : Aˣ) : A) * (z.val : A) * ((j a) * (u * g)).val =
        ((g⁻¹ : Aˣ) : A) * ((y : A) + (upperCornerAdjoint F y p.1 : A)) * g.val
      have hStep : (((u⁻¹ : Aˣ) : A) * (y : A) * (u : A)) =
          (y : A) + (upperCornerAdjoint F y p.1 : A) := by
        rw [show u = upperCornerUnit F he p.1 from rfl, upperCornerUnit_inv_conj,
          upperCornerAdjoint_apply]
      rw [← hStep]
      simp only [hy, mul_inv_rev, Units.val_mul, mul_assoc]
  -- The determinant change of variables is applied at each point of the Levi orbit.
  refine ⟨cM⁻¹ * (c₀ * cA), ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcM₀)
    (ENNReal.mul_ne_top hc₀ hcA), fun f hf => ?_⟩
  let g : Levi → ℝ≥0∞ := W.indicator (fun y => upperAdjointModulus F y *
    ∫⁻ p, f (P (y,p)) ∂υ.prod μK)
  have hg : Measurable g := ((measurable_upperAdjointModulus F).mul
    (hf.comp hP).lintegral_prod_right').indicator hW
  have hInner (q : LeftQuotient J) (z : CM(x)) :
      absE (adjointEta F (z : Levi)) * g (pM (q,z)) =
        absE (adjointEta F (z.val : A)) * ∫⁻ p, f (pA (Γ (q,p), t z)) ∂υ.prod μK := by
    induction q using Quotient.inductionOn with
    | h a =>
      let q := leftQuotientMap J a
      let y := pM (q,z)
      have hy : y = (a⁻¹ : Leviˣ).val * z.val * a.val := rfl
      have hyM : adjointEta F y = adjointEta F (z : Levi) := hy ▸ adjointEta_conj F a⁻¹ z.val
      have hyA : adjointEta F (y : A) = adjointEta F (z.val : A) := by
        rw [hy]
        exact adjointEta_conj F (j a)⁻¹ (z.val : A)
      change absE (adjointEta F (z : Levi)) * g y =
        absE (adjointEta F (z.val : A)) * ∫⁻ p, f (pA (Γ (q,p), t z)) ∂υ.prod μK
      by_cases hyr : (y : A) ∈ regularSet F A
      · have hδ₀ : upperAdjointModulus F y ≠ 0 := absE_ne_zero (fun hh =>
          (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hh) (LinearMap.ker_eq_bot.mpr
            (upperCornerAdjoint_bijective_of_mem_regularSet F he y hyr).injective))
        have hδTop : upperAdjointModulus F y ≠ ⊤ := absE_ne_top _
        let D := upperCornerAdjoint F y
        have hD : Measurable D := (LinearMap.toContinuousLinearMap D).continuous.measurable
        have hF : Measurable fun p : Upper × K => f (P (y,p)) :=
          (hf.comp hP).comp (measurable_const.prodMk measurable_id)
        have hI : (∫⁻ p, f (pA (Γ (q,p), t z)) ∂υ.prod μK) =
            (upperAdjointModulus F y)⁻¹ * ∫⁻ p, f (P (y,p)) ∂υ.prod μK := by
          simp_rw [hMaps]
          change (∫⁻ p, f (P (y,Prod.map D id p)) ∂υ.prod μK) = _
          calc
            _ = ∫⁻ p, f (P (y,p)) ∂(υ.prod μK).map (Prod.map D id) :=
              (lintegral_map (μ := υ.prod μK) hF (hD.prodMap measurable_id)).symm
            _ = _ := by
              rw [← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id,
                show D = upperCornerAdjoint F y from rfl, map_upperCornerAdjoint_addHaar F he y hyr,
                Measure.prod_smul_left, lintegral_smul_measure]
              rfl
        have hgY : g y = upperAdjointModulus F y * ∫⁻ p, f (P (y,p)) ∂υ.prod μK :=
          indicator_of_mem (show y ∈ W from hyr) _
        rw [hgY, ← hyM, ← hyA, adjointEtaAbs_idempotent F he y hyr, hI, pow_two]
        change _ = (absE (adjointEta F y) * (upperAdjointModulus F y * upperAdjointModulus F y)) *
          ((upperAdjointModulus F y)⁻¹ * ∫⁻ p, f (P (y,p)) ∂υ.prod μK)
        simp only [mul_assoc]
        rw [← mul_assoc (upperAdjointModulus F y) (upperAdjointModulus F y)⁻¹,
          ENNReal.mul_inv_cancel hδ₀ hδTop, one_mul]
      · have hgY : g y = 0 := indicator_of_notMem (show y ∉ W from hyr) _
        rw [hgY, mul_zero, ← hyA]
        have hη : adjointEta F (y : A) = 0 := by simpa [regularSet] using hyr
        rw [hη, show absE (0 : F) = 0 by simp [absE], zero_mul]
  have hRight : (∫⁻ p, absE (adjointEta F (p.2.val : A)) *
      (∫⁻ s, f (pA (Γ (p.1,s), t p.2)) ∂υ.prod μK) ∂σ.prod m) =
      c₀ * ∫⁻ p, absE (adjointEta F (p.2 : A)) * f (pA p) ∂τ.prod n := by
    have ht : Measurable t := t.toContinuousLinearEquiv.continuous.measurable
    have hηT : Measurable (fun z : CA(x) => absE (adjointEta F (z : A))) := by
      have hR : Continuous (fun z : CA(x) => (absE (adjointEta F (z : A))).toReal) := by
        simp only [absE_toReal_eq_residueNormalizedAbsoluteValue]
        exact (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
          ((continuous_adjointEta F A).comp continuous_subtype_val)
      convert hR.measurable.ennreal_ofReal using 1
      funext z
      exact (ENNReal.ofReal_toReal (absE_ne_top _)).symm
    let G (p : LeftQuotient H × CA(x)) := absE (adjointEta F (p.2 : A)) * f (pA p)
    have hG : Measurable G := (hηT.comp measurable_snd).mul (hf.comp hPA)
    let L (p : (LeftQuotient J × CM(x)) × (Upper × K)) := G (Γ (p.1.1,p.2), t p.1.2)
    have hL : Measurable L := hG.comp ((hΓ.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).prodMk (ht.comp (measurable_snd.comp measurable_fst)))
    calc
      _ = ∫⁻ p, ∫⁻ s, L (p,s) ∂υ.prod μK ∂σ.prod m := by
        apply lintegral_congr
        intro p
        have hp : Measurable fun s => f (pA (Γ (p.1,s), t p.2)) :=
          hf.comp (hPA.comp ((hΓ.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const))
        exact (lintegral_const_mul _ hp).symm
      _ = ∫⁻ z, ∫⁻ q, ∫⁻ s, L ((q,z),s) ∂υ.prod μK ∂σ ∂m :=
        lintegral_prod_symm' _ hL.lintegral_prod_right'
      _ = ∫⁻ z, c₀ * ∫⁻ q, G (q,t z) ∂τ ∂m := by
        apply lintegral_congr
        intro z
        have hm : Measurable (fun q => G (q,t z)) := hG.comp (measurable_id.prodMk measurable_const)
        change (∫⁻ q, ∫⁻ s, G (Γ (q,s), t z) ∂υ.prod μK ∂σ) = _
        calc
          _ = ∫⁻ p, G (Γ p, t z) ∂σ.prod (υ.prod μK) :=
            (lintegral_prod _ (hm.comp hΓ).aemeasurable).symm
          _ = ∫⁻ q, G (q,t z) ∂(σ.prod (υ.prod μK)).map Γ := (lintegral_map hm hΓ).symm
          _ = _ := by
            rw [hΓmap, lintegral_smul_measure]
            rfl
      _ = c₀ * ∫⁻ p, G p ∂τ.prod n := by
        let H₀ (z : CA(x)) := ∫⁻ q, G (q,z) ∂τ
        have hH₀ : Measurable H₀ := hG.lintegral_prod_left'
        calc
          _ = c₀ * ∫⁻ z, H₀ (t z) ∂m := lintegral_const_mul _ (hH₀.comp ht)
          _ = c₀ * ∫⁻ z, H₀ z ∂n := congrArg (c₀ * ·) (lintegral_map hH₀ ht).symm
          _ = _ := congrArg (c₀ * ·) (lintegral_prod_symm' _ hG).symm
  let V := pA '' {p | (p.2 : A) ∈ regularSet F A}
  change (∫⁻ y in U, g y ∂α) ≤ cM⁻¹ * (c₀ * cA) * ∫⁻ a, f a ∂β
  have hCancel (z : ℝ≥0∞) : cM⁻¹ * (cM * z) = z := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hcM₀ hcM, one_mul]
  calc
    _ = cM⁻¹ * (cM * ∫⁻ y in U, g y ∂α) := (hCancel _).symm
    _ = cM⁻¹ * (∫⁻ p, absE (adjointEta F (p.2 : Levi)) * g (pM p) ∂σ.prod m) :=
      congrArg (cM⁻¹ * ·) (hWeylM g hg).symm
    _ = cM⁻¹ * (∫⁻ p, absE (adjointEta F (p.2.val : A)) *
      (∫⁻ s, f (pA (Γ (p.1,s), t p.2)) ∂υ.prod μK) ∂σ.prod m) :=
      congrArg (cM⁻¹ * ·) (lintegral_congr (fun p => hInner p.1 p.2))
    _ = cM⁻¹ * (c₀ * ∫⁻ p, absE (adjointEta F (p.2 : A)) * f (pA p) ∂τ.prod n) :=
      congrArg (cM⁻¹ * ·) hRight
    _ = cM⁻¹ * (c₀ * (cA * ∫⁻ a in V, f a ∂β)) :=
      congrArg (fun r => cM⁻¹ * (c₀ * r)) (hWeylA f hf)
    _ ≤ _ := by
      rw [← mul_assoc c₀, ← mul_assoc]
      gcongr
      exact Measure.restrict_le_self

end Weyl

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
