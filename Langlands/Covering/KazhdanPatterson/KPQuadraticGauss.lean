import Langlands.Theta.WeilIndex.OneDimensional
import Langlands.Covering.KazhdanPatterson.KPQuadraticHaar
import Langlands.KTheory.HilbertNormResidueQuadraticProof
import Langlands.KTheory.HilbertNormResidueRingEquiv
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.ClassFieldTheory.Local.UniverseZero.UniverseZeroModel
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv

noncomputable section

namespace Langlands.KazhdanPatterson.Quadratic

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Theta LocalClassField
open scoped NNReal ENNReal

universe u

section Small
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [MeasurableSpace F] [BorelSpace F]

attribute [local instance] WeilIndex.Internal.secondCountableTopology_self
  WeilIndex.Internal.locallyCompactSpace_self WeilIndex.Internal.compactOpenExhaustion_self

local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

omit [MeasurableSpace F] [BorelSpace F] in
private theorem polar (ψ : UnitaryAdditiveCharacter F) (a : Fˣ) :
    secondDegreeBicharacter (fun x : F => ψ.complex (a * x ^ 2)) =
      fun x y => ψ.complex (2 * a * (x * y)) := by
  apply secondDegreeBicharacter_eq (isCharacterOfSecondDegree_mul_sq ψ a).ne_zero
  intro x y
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private def C (ψ : UnitaryAdditiveCharacter F) (μ : Measure F) (a : Fˣ) :=
  bicharacterFourierConstant μ (secondDegreeBicharacter (fun x : F => ψ.complex (a * x ^ 2)))

private theorem C_eq (ψ : UnitaryAdditiveCharacter F) (μ : Measure F) [μ.IsAddHaarMeasure]
    (a : Fˣ) : C ψ μ a = C ψ μ 1 / abv (a : F) := by
  obtain ⟨L, hc, ho, _⟩ := CompactOpenExhaustion.exists_superset (∅ : Set F) isCompact_empty
  let h := isCharacterOfSecondDegree_mul_sq ψ
  let A (b : Fˣ) : Set F := (h b).isSelfDualBicharacter.annihilator (L : Set F)
  have he : A a = (fun x => (a : F) * x) ⁻¹' A 1 := by
    ext x
    change (∀ y ∈ (L : Set F), secondDegreeBicharacter (fun z : F => ψ.complex (a * z ^ 2)) y x = 1) ↔
      ∀ y ∈ (L : Set F), secondDegreeBicharacter (fun z : F => ψ.complex ((1 : Fˣ) * z ^ 2)) y (a * x) = 1
    rw [polar, polar]
    simp only [Units.val_one, mul_one, show ∀ y : F, 2 * a * (y * x) = 2 * (y * (a * x)) by intro; ring]
  have hm : μ.real (A a) = (abv (a : F))⁻¹ * μ.real (A 1) := by
    have hs : MeasurableSet (A 1) := ((h 1).isSelfDualBicharacter.isOpen_annihilator hc).measurableSet
    rw [measureReal_def, he, ← Measure.map_apply (measurable_const_mul _) hs,
      map_mul_left_addHaar, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
      HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
    rfl
  unfold C
  rw [(h a).bicharacterFourierConstant_eq_measureReal_mul μ hc ho,
    (h 1).bicharacterFourierConstant_eq_measureReal_mul μ hc ho, hm]
  ring

private def factor (ψ : UnitaryAdditiveCharacter F) (a : Fˣ) : ℂ :=
  normalizedWeilIndex a ψ / Real.sqrt (abv (a : F))

private theorem factor_stable (ψ : UnitaryAdditiveCharacter F) (μ : Measure F) [μ.IsAddHaarMeasure]
    (a : Fˣ) : ∃ K : Set F, IsCompact K ∧ ∀ L : AddSubgroup F, IsCompact (L : Set F) →
      IsOpen (L : Set F) → K ⊆ L → (∫ x in (L : Set F), ψ.complex (a * x ^ 2) ∂μ) =
        (Real.sqrt (C ψ μ 1) * weilIndexOne ψ) * factor ψ a := by
  have h := isCharacterOfSecondDegree_mul_sq ψ a
  obtain ⟨M, hc, ho, ht⟩ := h.exists_addSubgroup_eq_one
  refine ⟨_, h.isCompact_annihilator hc ho, fun L hLc hLo hL => ?_⟩
  rw [setIntegral_eq_weilIndex h μ hc ho ht hLc hLo hL, factor, normalizedWeilIndex,
    ← weilIndexOne_scale, ← show C ψ μ a = bicharacterFourierConstant μ (secondDegreeBicharacter (fun x : F => ψ.complex (a * x ^ 2))) from rfl, C_eq,
    Real.sqrt_div (show 0 ≤ C ψ μ 1 from (bicharacterFourierConstant_pos μ _).le), Complex.ofReal_div]
  have hw := weilIndexOne_ne_zero ψ
  have ha := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((abv).pos a.ne_zero)).ne'
  field_simp

omit [MeasurableSpace F] [BorelSpace F] in
private theorem sign_eq (hζ : (primitiveRoots 2 F).Nonempty) (ε : rootsOfUnity 2 F →* ℂˣ)
    (hε : Function.Injective ε) (a b : Fˣ) :
    ((hilbertSymbol F a b : ℤ) : ℂ) = (ε (KTheory.hilbertNormResiduePairing hζ a b) : ℂ) := by
  let z := KTheory.hilbertNormResiduePairing hζ a b
  have hz : ((z : Fˣ) : F) = ((hilbertSymbol F a b : ℤ) : F) :=
    KTheory.hilbertNormResidue_quadratic hζ a b
  have he : (ε z : ℂ) ^ 2 = 1 := by
    have h : z ^ 2 = 1 := Subtype.ext z.property
    rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one]
  change _ = (ε z : ℂ)
  rcases hilbertSymbol_eq_one_or a b with hs | hs
  · have h : z = 1 := Subtype.ext (Units.ext (by simpa [hs] using hz))
    simp [hs, h]
  · rcases sq_eq_one_iff.mp he with h | h
    · have h1 : z = 1 := hε ((Units.ext h).trans (map_one ε).symm)
      rw [h1, hs] at hz
      norm_num at hz
    · simp [hs, h]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem factor_mul (ψ : UnitaryAdditiveCharacter F) (hζ : (primitiveRoots 2 F).Nonempty)
    (ε : rootsOfUnity 2 F →* ℂˣ) (hε : Function.Injective ε) (a b : Fˣ) :
    factor ψ (a*b) = factor ψ a * factor ψ b * (ε (KTheory.hilbertNormResiduePairing hζ a b) : ℂ) := by
  unfold factor
  rw [normalizedWeilIndex_mul, sign_eq hζ ε hε, Units.val_mul, map_mul,
    Real.sqrt_mul ((abv).nonneg _), Complex.ofReal_mul, div_mul_eq_div_div]
  ring

omit [MeasurableSpace F] [BorelSpace F] in
private theorem factor_sq (ψ : UnitaryAdditiveCharacter F) (a y : Fˣ) :
    factor ψ (a * y ^ 2) = factor ψ a / (abv y : ℂ) := by
  unfold factor
  rw [normalizedWeilIndex_mul_sq, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    Real.sqrt_mul ((abv).nonneg _), Real.sqrt_sq ((abv).nonneg _), Complex.ofReal_mul,
    div_mul_eq_div_div]

end Small
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

open CharZeroLocalField LocalClassField.UniverseZero

private theorem small_model (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    ∃ (E : Type) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (e : F ≃+* E), Continuous e ∧ Continuous e.symm := by
  let E := universeZeroModel (padicField F)
  let T := E.canonicalTopologicalData
  refine ⟨E.Carrier, E.field, T.valuativeRel, T.topology, T.localField,
    (universeZeroEquiv (padicField F)).symm.toRingEquiv, ?_⟩
  exact (universeZeroEquiv_continuous (padicField F) T (topologicalData F)).symm

variable [MeasurableSpace F] [BorelSpace F]

theorem exists_gauss (ψ : UnitaryAdditiveCharacter F) (μ : Measure F) [μ.IsAddHaarMeasure]
    (hζ : (primitiveRoots 2 F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity 2 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (ε : rootsOfUnity 2 F →* ℂˣ) (hε : Function.Injective ε) :
    ∃ (G : Fˣ → ℂ) (d : ℂ), G 1 = 1 ∧
      (∀ a b, G (a*b) = G a * G b * (ε (H a b) : ℂ)) ∧
      (∀ a y, G (a * y ^ 2) = G a / (LocalField.residueNormalizedAbsoluteValue F y : ℂ)) ∧
      ∀ a : Fˣ, ∃ K : Set F, IsCompact K ∧ ∀ L : AddSubgroup F, IsCompact (L : Set F) →
        IsOpen (L : Set F) → K ⊆ L → (∫ x in (L : Set F), ψ.complex (a * x ^ 2) ∂μ) = d * G a := by
  obtain ⟨E, _, _, _, _, e, he, he'⟩ := small_model F
  let : CharZero E := charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ν := μ.map e
  have : ν.IsAddHaarMeasure := e.toAddEquiv.isAddHaarMeasure_map μ he he'
  let χ := ψ.comapSurjective e.symm.toAddMonoidHom he' e.symm.surjective
  let u := Units.map e.toMonoidHom
  let r := e.toMulEquiv.restrictRootsOfUnity 2
  have hζ' : (primitiveRoots 2 E).Nonempty := by
    obtain ⟨x, hx⟩ := hζ
    exact ⟨e x, (mem_primitiveRoots (by decide : 0 < 2)).mpr
      (((mem_primitiveRoots (by decide : 0 < 2)).mp hx).map_of_injective e.injective)⟩
  refine ⟨fun a => factor χ (u a), Real.sqrt (C χ ν 1) * weilIndexOne χ, ?_, ?_, ?_, ?_⟩
  · simp [factor, normalizedWeilIndex_one]
  · intro a b
    have H0 : H a b = KTheory.hilbertNormResiduePairing hζ a b := by
      rcases hH with h | h <;> rw [h]
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply]
      apply inv_eq_of_mul_eq_one_right
      rw [← sq]
      exact Subtype.ext (KTheory.hilbertNormResiduePairing hζ a b).property
    dsimp only
    rw [map_mul, factor_mul χ hζ' (ε.comp r.symm.toMonoidHom) (hε.comp r.symm.injective), H0]
    unfold u
    rw [KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζ' a b]
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, r.symm_apply_apply]
  · intro a y
    dsimp only
    rw [map_mul, map_pow, factor_sq, ← BaseChange.residueNormalizedAbsoluteValue_ringEquiv e he he' y]
    rfl
  · intro a
    obtain ⟨K, hK, h⟩ := factor_stable χ ν (u a)
    refine ⟨e.symm '' K, hK.image he', fun L hc ho hL => ?_⟩
    let L' := L.comap e.symm.toAddMonoidHom
    have hl : (L' : Set E) = e '' (L : Set F) := by
      ext y
      change e.symm y ∈ (L : Set F) ↔ _
      exact ⟨fun h => ⟨_, h, e.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hp : e ⁻¹' (L' : Set E) = (L : Set F) := by
      rw [hl, Set.preimage_image_eq _ e.injective]
    have hi := h L' (by rw [hl]; exact hc.image he) (ho.preimage he') (fun x hx => hL ⟨x, hx, rfl⟩)
    have hm : MeasurableEmbedding e := (Homeomorph.mk e.toEquiv he he').measurableEmbedding
    unfold ν at hi
    rw [hm.setIntegral_map, hp] at hi
    refine Eq.trans (setIntegral_congr_fun ho.measurableSet fun x _ => ?_) hi
    change ψ.complex _ = ψ.complex (e.symm (e (a : F) * e x ^ 2))
    rw [← map_pow, ← map_mul, e.symm_apply_apply]

end Langlands.KazhdanPatterson.Quadratic
