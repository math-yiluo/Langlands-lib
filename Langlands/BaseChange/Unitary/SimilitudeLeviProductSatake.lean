import Langlands.BaseChange.Unitary.SimilitudeLeviProductHaar
import Langlands.BaseChange.Unitary.SimilitudeLeviProductModulus
import Langlands.BaseChange.Unitary.SimilitudeChartProductSatake

/-! # Satake transforms of external products on a similitude Levi -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.GeneralLinear Langlands.HarmonicAnalysis
open scoped NNReal

namespace Langlands.BaseChange.Unitary

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} {A : Type*}
  [∀ i, Monoid (T i)] [Monoid A]

/-- The restriction to a leading factor of the torus character in product coordinates. -/
def productLeadingCharacter (χ : (∀ i, T i) × A →* ℂˣ) (i : ι) : T i →* ℂˣ :=
  factorCharacter (χ.comp (MonoidHom.inl _ _)) i

/-- The restriction to the last factor of the torus character in product coordinates. -/
def productLastCharacter (χ : (∀ i, T i) × A →* ℂˣ) : A →* ℂˣ :=
  χ.comp (MonoidHom.inr _ _)

private theorem productCharacter_apply (χ : (∀ i, T i) × A →* ℂˣ) (x : (∀ i, T i) × A) :
    χ x = (∏ i, productLeadingCharacter χ i (x.1 i)) * productLastCharacter χ x.2 := by
  change χ x = (∏ i, (χ.comp (MonoidHom.inl _ _)) (Pi.mulSingle i (x.1 i))) * χ (1, x.2)
  rw [← map_pi_eq_prod_mulSingle]
  change χ x = χ (x.1, 1) * χ (1, x.2)
  rw [← map_mul]
  simp

private def normalizedSatakeIntegral {T U : Type*} [Monoid T] [MeasurableSpace T]
    [MeasurableSpace U] (μT : Measure T) (μU : Measure U) (d : T → ℝ≥0)
    (χ : T →* ℂˣ) (f : T → U → ℂ) : ℂ :=
  ∫ t, (∫ u, f t u ∂μU) * (χ t : ℂ) * (Real.sqrt (d t) : ℂ) ∂μT

private theorem integral_productSatake {U : ι → Type*} {V : Type*}
    [∀ i, MeasurableSpace (T i)] [MeasurableSpace A]
    [∀ i, MeasurableSpace (U i)] [MeasurableSpace V]
    (μT : ∀ i, Measure (T i)) (νT : Measure A) (μU : ∀ i, Measure (U i)) (νU : Measure V)
    [∀ i, SigmaFinite (μT i)] [SigmaFinite νT] [∀ i, SigmaFinite (μU i)] [SigmaFinite νU]
    (d : ∀ i, T i → ℝ≥0) (e : A → ℝ≥0) (χ : (∀ i, T i) × A →* ℂˣ)
    (f : ∀ i, T i → U i → ℂ) (g : A → V → ℂ) :
    normalizedSatakeIntegral ((Measure.pi μT).prod νT) ((Measure.pi μU).prod νU)
      (fun t => (∏ i, d i (t.1 i)) * e t.2) χ
      (fun t u => (∏ i, f i (t.1 i) (u.1 i)) * g t.2 u.2) =
    (∏ i, normalizedSatakeIntegral (μT i) (μU i) (d i) (productLeadingCharacter χ i) (f i)) *
      normalizedSatakeIntegral νT νU e (productLastCharacter χ) g := by
  let a (i : ι) (t : T i) : ℂ :=
    (∫ u, f i t u ∂μU i) * (productLeadingCharacter χ i t : ℂ) * (Real.sqrt (d i t) : ℂ)
  let b (t : A) : ℂ :=
    (∫ u, g t u ∂νU) * (productLastCharacter χ t : ℂ) * (Real.sqrt (e t) : ℂ)
  calc
    _ = ∫ t : (∀ i, T i) × A, (∏ i, a i (t.1 i)) * b t.2 ∂(Measure.pi μT).prod νT := by
      unfold normalizedSatakeIntegral
      congr 1
      funext t
      change ((∫ u : (∀ i, U i) × V, (∏ i, f i (t.1 i) (u.1 i)) * g t.2 u.2
        ∂(Measure.pi μU).prod νU) * (χ t : ℂ) *
          (Real.sqrt (((∏ i, d i (t.1 i)) * e t.2 : ℝ≥0) : ℝ) : ℂ)) = _
      rw [integral_prod_mul (μ := Measure.pi μU) (ν := νU)
          (fun u : ∀ i, U i => ∏ i, f i (t.1 i) (u i)) (g t.2),
        integral_fintype_prod_eq_prod (fun i => f i (t.1 i)) (μ := μU),
        productCharacter_apply χ t]
      rw [NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg (∏ i, d i (t.1 i))),
        Complex.ofReal_mul, NNReal.coe_prod,
        Real.sqrt_prod _ (fun i _ => NNReal.coe_nonneg (d i (t.1 i))), Complex.ofReal_prod]
      simp only [Units.val_mul, Units.coe_prod, a, b, Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by
      rw [integral_prod_mul (μ := Measure.pi μT) (ν := νT) (fun t => ∏ i, a i (t i)) b,
        integral_fintype_prod_eq_prod a (μ := μT)]
      rfl

end Product

namespace SimilitudeModel

open Langlands.Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
  (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace
attribute [local instance] SimilitudeModel.linearSecondCountable

local instance satakeSecondCountableSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G]
    (J : Subgroup G) : SecondCountableTopology J :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance satakeSecondCountableUnipotent (k : ℕ) :
    SecondCountableTopology (upperUnipotent k C.M) := by
  let := C.linearSecondCountable k
  exact TopologicalSpace.Subtype.secondCountableTopology _

local instance satakeMeasurableLinear (k : ℕ) : MeasurableSpace (GeneralLinear k C.M) := borel _
local instance satakeBorelLinear (k : ℕ) : BorelSpace (GeneralLinear k C.M) := ⟨rfl⟩

/-- Normalized Satake integral on a leading general linear factor. -/
def linearBlockSatakeTransform {k : ℕ} (f : GeneralLinear k C.M → ℂ)
    (χ : C.diagonalBlock k →* ℂˣ) : ℂ :=
  normalizedSatakeIntegral (Measure.haarMeasure (levelPositiveCompacts (C.diagonalBlockLevel k)))
    (Measure.haarMeasure (levelPositiveCompacts (C.upperUnipotentBlockLevel k)))
    (C.linearBlockModulus (k := k)) χ (fun t u => f (t.val * u.val))

private theorem leviSatakeTransform_eq_integral_in_coordinates
    {T U : Type*} [Group T] [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [Group U] [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    (eT : C.T ≃ₜ* T) (eU : C.leviBorelRadical P ≃ₜ* U)
    (μT : Measure T) (μU : Measure U)
    (hT : C.torusHaar = μT.map eT.symm) (hU : C.leviBorelRadicalVolume P = μU.map eU.symm)
    (f : SchwartzBruhat (C.standardLevi P)) (χ : C.T →* ℂˣ) :
    C.leviSatakeTransform P f χ =
      normalizedSatakeIntegral μT μU (fun t => C.leviBorelModulusChar P (eT.symm t))
        (χ.comp eT.symm.toMonoidHom) (fun t u =>
          f ⟨(eT.symm t).val * (eU.symm u).val, (C.standardLevi P).mul_mem
            (C.torus_le_standardLevi P (eT.symm t).property) (eU.symm u).property.2⟩) := by
  rw [C.leviSatakeTransform_eq P, hT, hU]
  let eT' := eT.symm.toHomeomorph.toMeasurableEquiv
  let eU' := eU.symm.toHomeomorph.toMeasurableEquiv
  change (∫ t : C.T, (∫ u, f ⟨t.val * u.val, (C.standardLevi P).mul_mem
      (C.torus_le_standardLevi P t.property) u.property.2⟩ ∂μU.map eU') *
      (χ t : ℂ) * (Real.sqrt (C.leviBorelModulusChar P t) : ℂ) ∂μT.map eT') = _
  rw [integral_map_equiv eT']
  unfold normalizedSatakeIntegral
  simp_rw [integral_map_equiv eU']
  rfl

set_option maxHeartbeats 1800000 in
include hO in
/-- In a Levi with a middle block, the value on an external product is the
product of the linear block transforms and the middle similitude transform. -/
theorem leviSatakeTransform_eq_productMiddle
    (i : MiddleBlock B) [NeZero (B.size i.val)]
    (f : SchwartzBruhat (C.standardLevi P))
    (fL : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M → ℂ)
    (fA : SchwartzBruhat (C.antidiagonalRank (B.size i.val)).G)
    (hf : ∀ x, let p := C.leviProductEquivMiddle B P hP hB i x
      f x = (∏ j, fL j (p.1 j)) * fA p.2)
    (χ : C.T →* ℂˣ) :
    let χ' := χ.comp (C.leviTorusEquivMiddle B P hP hB i).symm.toMonoidHom
    C.leviSatakeTransform P f χ =
      (∏ j, C.linearBlockSatakeTransform (fL j) (productLeadingCharacter χ' j)) *
        (C.antidiagonalRank (B.size i.val)).satakeTransform fA (productLastCharacter χ') := by
  intro χ'
  let A := C.antidiagonalRank (B.size i.val)
  let e := C.leviProductEquivMiddle B P hP hB i
  let eT := C.leviTorusEquivMiddle B P hP hB i
  let eU := C.leviRadicalEquivMiddle B P hP hB i
  let μT (j : LeadingBlock B) := Measure.haarMeasure (levelPositiveCompacts (C.diagonalBlockLevel (B.size j.val)))
  let μU (j : LeadingBlock B) := Measure.haarMeasure (levelPositiveCompacts (C.upperUnipotentBlockLevel (B.size j.val)))
  have : ∀ j, SigmaFinite (μT j) := fun _ => Measure.sigmaFinite_haarMeasure
  have : ∀ j, SigmaFinite (μU j) := fun _ => Measure.sigmaFinite_haarMeasure
  have : SigmaFinite A.torusHaar := A.sigmaFinite_torusHaar
  have : SigmaFinite A.radicalHaar := A.sigmaFinite_radicalHaar
  have hT : C.torusHaar = Measure.map eT.symm ((Measure.pi μT).prod A.torusHaar) :=
    C.torusHaar_eq_map_productMiddle B P hP hB O hO i
  have hU : C.leviBorelRadicalVolume P = Measure.map eU.symm ((Measure.pi μU).prod A.radicalHaar) :=
    C.leviBorelRadicalVolume_eq_map_productMiddle B P hP hB O hO i
  refine (C.leviSatakeTransform_eq_integral_in_coordinates P eT eU _ _ hT hU f χ).trans ?_
  have hd (t) : C.leviBorelModulusChar P (eT.symm t) =
      (∏ j, C.linearBlockModulus (t.1 j)) * A.borelModulus t.2 := by
    have H := C.leviBorelModulusChar_eq_productMiddle B P hP hB i (eT.symm t)
    change _ = (∏ j, C.linearBlockModulus ((eT (eT.symm t)).1 j)) *
      A.borelModulus (eT (eT.symm t)).2 at H
    simpa only [eT.apply_symm_apply] using H
  let tL (t) : C.standardLevi P := ⟨(eT.symm t).val, C.torus_le_standardLevi P (eT.symm t).property⟩
  let uL (u) : C.standardLevi P := ⟨(eU.symm u).val, (eU.symm u).property.2⟩
  have htest (t) (u) : f (tL t * uL u) =
      (∏ j, fL j ((t.1 j).val * (u.1 j).val)) * fA (t.2.val * u.2.val) := by
    refine (hf (tL t * uL u)).trans ?_
    have ht : e (tL t) = (fun j => (t.1 j).val, t.2.val) := by
      change (fun j => ((eT (eT.symm t)).1 j).val, (eT (eT.symm t)).2.val) = _
      rw [eT.apply_symm_apply]
    have hu : e (uL u) = (fun j => (u.1 j).val, u.2.val) := by
      change (fun j => ((eU (eU.symm u)).1 j).val, (eU (eU.symm u)).2.val) = _
      rw [eU.apply_symm_apply]
    change (∏ j, fL j ((e (tL t * uL u)).1 j)) * fA (e (tL t * uL u)).2 = _
    rw [map_mul, ht, hu]
    rfl
  change normalizedSatakeIntegral _ _ (fun t => C.leviBorelModulusChar P (eT.symm t)) χ'
    (fun t u => f (tL t * uL u)) = _
  rw [funext hd, funext fun t => funext (htest t)]
  exact integral_productSatake μT A.torusHaar μU A.radicalHaar
    (fun _ => C.linearBlockModulus) A.borelModulus χ'
    (fun j t u => fL j (t.val * u.val)) (fun t u => fA (t.val * u.val))

section Multiplier

variable [SecondCountableTopology S] (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))

local instance satakeMeasurableUnits : MeasurableSpace Sˣ := borel _
local instance satakeBorelUnits : BorelSpace Sˣ := ⟨rfl⟩

local instance satakeSecondCountableUnits : SecondCountableTopology Sˣ := by
  let : SecondCountableTopology Sᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- Satake integral on the multiplier torus, with the torus level of volume one. -/
def multiplierSatakeTransform (f : Sˣ → ℂ) (χ : (⊤ : Subgroup Sˣ) →* ℂˣ) : ℂ :=
  ∫ t : (⊤ : Subgroup Sˣ), f t.val * (χ t : ℂ)
    ∂Measure.haarMeasure (levelPositiveCompacts (multiplierTorusLevel O ho hc))

set_option maxHeartbeats 1800000 in
include hO in
/-- In a Levi with no middle block, the value on an external product is the
product of the linear block transforms and the multiplier torus integral. -/
theorem leviSatakeTransform_eq_productMultiplier
    (h : IsEmpty (MiddleBlock B))
    (f : SchwartzBruhat (C.standardLevi P))
    (fL : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M → ℂ)
    (fA : Sˣ → ℂ)
    (hf : ∀ x, let p := C.leviProductEquivMultiplier B P hP hB h x
      f x = (∏ j, fL j (p.1 j)) * fA p.2)
    (χ : C.T →* ℂˣ) :
    let χ' := χ.comp (C.leviTorusEquivMultiplier B P hP hB h).symm.toMonoidHom
    C.leviSatakeTransform P f χ =
      (∏ j, C.linearBlockSatakeTransform (fL j) (productLeadingCharacter χ' j)) *
        multiplierSatakeTransform O ho hc fA (productLastCharacter χ') := by
  intro χ'
  let e := C.leviProductEquivMultiplier B P hP hB h
  let eT := C.leviTorusEquivMultiplier B P hP hB h
  let eU := C.leviRadicalEquivMultiplier B P hP hB (NeZero.pos n) h
  let μT (j : LeadingBlock B) := Measure.haarMeasure (levelPositiveCompacts (C.diagonalBlockLevel (B.size j.val)))
  let μU (j : LeadingBlock B) := Measure.haarMeasure (levelPositiveCompacts (C.upperUnipotentBlockLevel (B.size j.val)))
  let νT := Measure.haarMeasure (levelPositiveCompacts (multiplierTorusLevel O ho hc))
  let νU := Measure.haarMeasure (levelPositiveCompacts (multiplierRadicalLevel O ho hc))
  have : ∀ j, SigmaFinite (μT j) := fun _ => Measure.sigmaFinite_haarMeasure
  have : ∀ j, SigmaFinite (μU j) := fun _ => Measure.sigmaFinite_haarMeasure
  have : SigmaFinite νT := Measure.sigmaFinite_haarMeasure
  have : SigmaFinite νU := Measure.sigmaFinite_haarMeasure
  have hT : C.torusHaar = Measure.map eT.symm ((Measure.pi μT).prod νT) :=
    C.torusHaar_eq_map_productMultiplier B P hP hB O hO ho hc h
  have hU : C.leviBorelRadicalVolume P = Measure.map eU.symm ((Measure.pi μU).prod νU) :=
    C.leviBorelRadicalVolume_eq_map_productMultiplier B P hP hB O hO ho hc h
  refine (C.leviSatakeTransform_eq_integral_in_coordinates P eT eU _ _ hT hU f χ).trans ?_
  have hd (t) : C.leviBorelModulusChar P (eT.symm t) =
      (∏ j, C.linearBlockModulus (t.1 j)) * 1 := by
    have H := C.leviBorelModulusChar_eq_productMultiplier B P hP hB h (eT.symm t)
    change _ = ∏ j, C.linearBlockModulus ((eT (eT.symm t)).1 j) at H
    simpa only [eT.apply_symm_apply, mul_one] using H
  let tL (t) : C.standardLevi P := ⟨(eT.symm t).val, C.torus_le_standardLevi P (eT.symm t).property⟩
  let uL (u) : C.standardLevi P := ⟨(eU.symm u).val, (eU.symm u).property.2⟩
  have htest (t) (u) : f (tL t * uL u) =
      (∏ j, fL j ((t.1 j).val * (u.1 j).val)) * fA t.2.val := by
    refine (hf (tL t * uL u)).trans ?_
    have ht : e (tL t) = (fun j => (t.1 j).val, t.2.val) := by
      change (fun j => ((eT (eT.symm t)).1 j).val, (eT (eT.symm t)).2.val) = _
      rw [eT.apply_symm_apply]
    have hu : e (uL u) = (fun j => (u.1 j).val, u.2.val) := by
      change (fun j => ((eU (eU.symm u)).1 j).val, (eU (eU.symm u)).2.val) = _
      rw [eU.apply_symm_apply]
    change (∏ j, fL j ((e (tL t * uL u)).1 j)) * fA (e (tL t * uL u)).2 = _
    rw [map_mul, ht, hu]
    change (∏ j, fL j ((t.1 j).val * (u.1 j).val)) * fA (t.2.val * u.2.val) = _
    rw [Subgroup.mem_bot.mp u.2.property, mul_one]
  have hwhole : (multiplierRadicalLevel O ho hc).subgroup = ⊤ := by
    apply eq_top_iff.mpr
    intro u _
    rw [Subsingleton.elim u 1]
    exact one_mem _
  have hmass : νU Set.univ = 1 := by
    have H : νU ((multiplierRadicalLevel O ho hc).subgroup : Set (⊥ : Subgroup Sˣ)) = 1 :=
      Measure.haarMeasure_self
    simpa only [hwhole, Subgroup.coe_top] using H
  have hlast : normalizedSatakeIntegral νT νU (fun _ => 1) (productLastCharacter χ')
      (fun t _ => fA t.val) = multiplierSatakeTransform O ho hc fA (productLastCharacter χ') := by
    unfold normalizedSatakeIntegral multiplierSatakeTransform
    simp only [integral_const, Measure.real, hmass, ENNReal.toReal_one, one_smul,
      NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
    rfl
  change normalizedSatakeIntegral _ _ (fun t => C.leviBorelModulusChar P (eT.symm t)) χ'
    (fun t u => f (tL t * uL u)) = _
  rw [funext hd, funext fun t => funext (htest t), ← hlast]
  exact integral_productSatake μT νT μU νU
    (fun _ => C.linearBlockModulus) (fun _ => 1) χ'
    (fun j t u => fL j (t.val * u.val)) (fun t _ => fA t.val)

end Multiplier

end SimilitudeModel

end Langlands.BaseChange.Unitary
