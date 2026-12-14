import Langlands.Representation.Shahidi.AdjacentExchangeGamma
import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.RankinSelberg.RationalGammaComparison

/-! # Rational comparison by the stabilized adjacent seed -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T
open RankinSelberg.InducedTailIntermediate
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
local notation "G₊" => GeneralLinear (m + 1 + 1) F.Carrier
private local instance glTopologicalGroup : IsTopologicalGroup G :=
  (T).generalLinearTopologicalGroup (m + 1)

local notation "G₀" => GeneralLinear m F.Carrier
local notation "Q₀" => LeftQuotient (upperUnipotent m F.Carrier)
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "M" => unipotentQuotientHaar F.Carrier m
local notation "qF" => PadicField.TopologicalData.residueCardinality T

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (1 + m + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ (1 + m) π₂)
  (β : InvariantPositiveForm π₁) (hπ₁ : IsAdmissible π₁)
  (hc : ∀ K : OpenSubgroup (GeneralLinear (m + 1) F.Carrier),
    ∃ L : OpenSubgroup (GeneralLinear (m + 1) F.Carrier), IsCompact (L : Set (GeneralLinear (m + 1) F.Carrier)) ∧ L ≤ K)

local notation "dn" => equalRankExchangeUnipotentHaar F μ m
local notation "b" => (1 + m) + 1
local notation "hr" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos (1 + m)
local notation "Gsum" => GeneralLinear ((m + 1) + ((1 + m) + 1)) F.Carrier
local notation "IMat" => Matrix (Fin ((1 + m) + 1)) (Fin (m + 1)) F.Carrier
local notation "μJ" => rectangularMeasure μ r (1 + (m + 1))
local notation "μI" => rectangularMeasure μ b r
local notation "ρ" => pairRepresentation hr hb π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)

private local instance matrixSecondCountable (i j : ℕ) : SecondCountableTopology (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin i → Fin j → F.Carrier))
private local instance matrixBorelAll (i j : ℕ) : BorelSpace (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin i → Fin j → F.Carrier))

open LocalFactor
local notation "B" => jacquetMatrixLattice F b r 0

private theorem compactBox : IsCompact (B : Set IMat) := jacquetMatrixLattice_isCompact F b r 0

/-- The level-zero matrix lattice cutoff, with source Fourier value one. -/
def adjacentJacquetUnitTest : SchwartzBruhat IMat :=
  (((μI).real (B : Set IMat) : ℝ) : ℂ)⁻¹ • Hecke.TestFunction.characteristic
    ⟨(compactBox F m).isClosed, (B).isOpen⟩ (compactBox F m)

local notation "φ" => adjacentJacquetUnitTest F m μ
local notation "χ" => rectangularExchangePhasedCutoff F m 0 ψ φ

private theorem phasedIndicator (hψ : (T).additiveConductor ψ = 0) :
    χ = (B : Set IMat).indicator (fun _ => (((μI).real (B : Set IMat) : ℝ) : ℂ)⁻¹) := by
  have htriv := ((T).additiveTrivialAt_iff_le_conductor ψ 0).mpr (by rw [hψ])
  funext Z
  change ψ.complex (-(Z (Fin.last (1 + m)) 0)) * ((((μI).real (B : Set IMat) : ℝ) : ℂ)⁻¹ *
    (B : Set IMat).indicator (fun _ => (1 : ℂ)) Z) = _
  by_cases hZ : Z ∈ B
  · have h := htriv _ ((mem_jacquetMatrixLattice F).mp ((B).neg_mem hZ) (Fin.last (1 + m)) 0)
    have he : ψ.complex (-(Z (Fin.last (1 + m)) 0)) = 1 := congrArg (fun u : Circle => (u : ℂ)) h
    rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ, he, one_mul, mul_one]
  · rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hZ, mul_zero, mul_zero]

theorem adjacentJacquetUnitTest_integral (hψ : (T).additiveConductor ψ = 0) :
    (∫ Z, χ Z ∂μI) = 1 := by
  have hm := (B).isOpen.measure_pos μI ⟨0, (B).zero_mem⟩
  have hp : 0 < (μI).real (B : Set IMat) :=
    ENNReal.toReal_pos hm.ne' (compactBox F m).measure_lt_top.ne
  rw [phasedIndicator F m ψ μ hψ, integral_indicator_const _ (B).isOpen.measurableSet,
    Complex.real_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

set_option maxHeartbeats 2600000 in
private theorem sourceValue (hψ : (T).additiveConductor ψ = 0) (v : V₁) (v₂ : V₂)
    (s : ℂ) (f : (T).ShahidiSourceSpace hr hb s π₁ π₂)
    (hf : IsRectangularExchangeSeed F m 0 π₁ π₂ s v v₂ f φ)
    (x : ℂ) (hx : HasLeviJacquetIntegral m (1 + m) ψ (pairFunctional ℓ₁.val ℓ₂.val) μI
      ((T).shahidiSourceEval hr hb s π₁ π₂ f) x) : x = ℓ₁.val v * ℓ₂.val v₂ := by
  obtain ⟨H, hH, K, hK, hs⟩ := hx
  obtain ⟨L, hL, hKL, hLH⟩ := exists_compactOpen_radical_contains F H hH
    ((K : Set IMat) ∪ (B : Set IMat)) (hK.union (compactBox F m))
  have hv := (hs L hL (fun _ hk => hKL (Or.inl hk)) hLH).2
  have he : jacquetIntegrand m (1 + m) ψ (pairFunctional ℓ₁.val ℓ₂.val)
      ((T).shahidiSourceEval hr hb s π₁ π₂ f) = fun Z => χ Z * (ℓ₁.val v * ℓ₂.val v₂) :=
    funext (rectangularExchange_sourceIntegrand F m 0 π₁ π₂ s v v₂ ψ ℓ₁.val ℓ₂.val f φ hf)
  have heL : (∫ Z in (L : Set IMat), χ Z ∂μI) = ∫ Z, χ Z ∂μI := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards with Z hZ
    rw [phasedIndicator F m ψ μ hψ, Set.indicator_of_notMem (show Z ∉ B from
      fun hz => hZ (hKL (Or.inr hz)))]
  rw [he, integral_mul_const, heL, adjacentJacquetUnitTest_integral F m ψ μ hψ, one_mul] at hv
  exact hv.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3500 in
/-- The stabilized coefficient times the reflected gamma value, the sign
and the forward measure factor is one at every common regular parameter. -/
theorem adjacentStableCoefficient_mul_gamma (hψ : (T).additiveConductor ψ = 0)
    (ν : Measure Q₀) (κ : ℝ) (hn : AdjacentNormalization.{uF, uV} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) (hβ : IsWhittakerPairingNormalized ψ m π₁ β ℓ₁ dn)
    (hπ₂ : IsSmooth π₂) (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (ω : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω)
    (Γ : RationalFunctions) (hΓ : HasAdjacentExchangeGamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc Γ)
    (v : V₁) (v₂ : V₂) (hv : ℓ₁.val v ≠ 0)
    (hv₂ : ℓ₂.val v₂ ≠ 0)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂)))
    (s : ℂ) (hs : Γ.denom.eval (spectralPoint qF (1 - s)) ≠ 0) (a : ℂ)
    (ha : IsLeviLocalCoefficientAt m (1 + m) ψ ρ (pairFunctional ℓ₁.val ℓ₂.val)
      (pairFunctional ℓ₁.val ℓ₂.val) μI μI μJ ((T).shahidiSourceFunctions π₁ π₂ s) a) :
    ((ω (-1) : ℂ) ^ (r + 1) * (κ : ℂ)) * a * Γ.eval (RingHom.id ℂ) (spectralPoint qF (1 - s)) = 1 := by
  obtain ⟨f, hf⟩ := exists_rectangularExchangeSeed F m 0 π₁ π₂ s v v₂ hπ₁.1 hπ₂ φ
  obtain ⟨ha₀, A, x, y, hA, hx, hy, hxy⟩ := ha _ ⟨f, rfl⟩
  have hx' := sourceValue F m π₁ π₂ ψ μ ℓ₁ ℓ₂ hψ v v₂ s f hf x hx
  have hy' := adjacentSwappedJacquet_eq_gamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc ν κ hn hμ hβ hπ₂
    hcusp hirr ω hω Γ hΓ v v₂ hv hW s hs f φ hf A hA y hy
  rw [adjacentJacquetUnitTest_integral F m ψ μ hψ, mul_one, hxy, hx'] at hy'
  have he := mul_right_cancel₀ (mul_ne_zero hv hv₂) hy'
  refine Eq.trans ?_ (mul_inv_cancel₀ ha₀)
  rw [he]
  ring

private theorem reflected_identity {q : ℕ} (hq : 1 < q) (δ : ℂˣ) (hδ : (δ : ℂ) = (q : ℂ)⁻¹)
    (u : ℂ) (C Γ : RationalFunctions) (A : ℝ)
    (h : ∀ s : ℂ, A < s.re → C.denom.eval (spectralPoint q s) ≠ 0 ∧
      (Γ.denom.eval (spectralPoint q (1 - s)) ≠ 0 →
        u * C.eval (RingHom.id ℂ) (spectralPoint q s) * Γ.eval (RingHom.id ℂ) (spectralPoint q (1 - s)) = 1)) :
    RatFunc.C u * C * RationalReflection.subst δ Γ = 1 := by
  let R := RationalReflection.subst δ Γ
  let S := ((fun t : ℝ => spectralPoint q (t : ℂ)) '' Set.Ioi A) \ {x | R.denom.IsRoot x}
  have hS : S.Infinite := (infinite_spectralPoints_on_right hq A).sdiff
    (Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero R))
  have hp (x : ℂ) (hx : x ∈ S) : RationalEvaluation.RegularAt (RatFunc.C u * C * R) x ∧
      RatFunc.eval (RingHom.id ℂ) x (RatFunc.C u * C * R) = RatFunc.eval (RingHom.id ℂ) x 1 := by
    obtain ⟨t, ht, rfl⟩ := hx.1
    let s : ℂ := t
    have hR : RationalEvaluation.RegularAt R (spectralPoint q s) := hx.2
    obtain ⟨hC, hval⟩ := h s (by simpa only [s, Complex.ofReal_re, Set.mem_Ioi] using ht)
    have hC' : RationalEvaluation.RegularAt C (spectralPoint q s) := hC
    have hu : RationalEvaluation.RegularAt (RatFunc.C u) (spectralPoint q s) := by
      simp [RationalEvaluation.RegularAt]
    have hR' : RationalEvaluation.RegularAt R ((δ : ℂ) / spectralPoint q (1 - s)) := by
      rw [hδ, ← spectralPoint_one_sub hq, sub_sub_cancel]
      exact hR
    have hΓ := RationalEvaluation.regular_subst δ (spectralPoint_ne_zero hq (1 - s)) hR'
    have he := RationalEvaluation.eval_subst δ (spectralPoint_ne_zero hq (1 - s)) hR'
    rw [show R = RationalReflection.subst δ Γ from rfl, RationalReflection.subst_subst] at hΓ he
    rw [hδ, ← spectralPoint_one_sub hq, sub_sub_cancel] at he
    refine ⟨(hu.mul hC').mul hR, ?_⟩
    change RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) (RatFunc.C u * C * R) = _
    rw [RationalEvaluation.eval_mul (hu.mul hC') hR, RationalEvaluation.eval_mul hu hC',
      RatFunc.eval_C, RingHom.id_apply, RatFunc.eval_one]
    exact (congrArg (u * C.eval (RingHom.id ℂ) (spectralPoint q s) * ·) he.symm).trans (hval hΓ)
  exact rationalFunction_eq_of_infinite_eval_eq _ _ S hS (fun x hx => (hp x hx).1)
    (fun _ _ => by simp) (fun x hx => (hp x hx).2)

set_option maxHeartbeats 3200000 in
/-- The rational reflection identity for the coefficient with the same
additive measure in all three rectangular integrals. -/
theorem adjacentStableCoefficient_reflection (hψ : (T).additiveConductor ψ = 0)
    (ν : Measure Q₀) (κ : ℝ) (hn : AdjacentNormalization.{uF, uV} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) (hβ : IsWhittakerPairingNormalized ψ m π₁ β ℓ₁ dn)
    (hπ₂ : IsSmooth π₂) (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (ω : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω)
    (Γ : RationalFunctions) (hΓ : HasAdjacentExchangeGamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc Γ)
    (v : V₁) (v₂ : V₂) (hv : ℓ₁.val v ≠ 0)
    (hv₂ : ℓ₂.val v₂ ≠ 0)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂)))
    (δ : ℂˣ) (hδ : (δ : ℂ) = (qF : ℂ)⁻¹) (C : RationalFunctions)
    (hC : (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ μI μI μJ C) :
    RatFunc.C ((ω (-1) : ℂ) ^ (r + 1) * (κ : ℂ)) * C * RationalReflection.subst δ Γ = 1 := by
  have hℓ₁ : ℓ₁.val ≠ 0 := fun h => hv (by rw [h]; rfl)
  have hℓ₂ : ℓ₂.val ≠ 0 := fun h => hv₂ (by rw [h]; rfl)
  obtain ⟨A, hA⟩ := hC.2 ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂
  apply reflected_identity (T).residueCardinality_gt_one δ hδ _ _ _ A
  intro s hs
  obtain ⟨hrg, -, ha⟩ := hA s hs
  exact ⟨hrg, fun hreg => adjacentStableCoefficient_mul_gamma F m π₁ π₂ ψ μ ℓ₁ ℓ₂ β hπ₁ hc
    hψ ν κ hn hμ hβ hπ₂ hcusp hirr ω hω Γ hΓ v v₂ hv hv₂ hW s hreg _ ha⟩

end Langlands.Shahidi
