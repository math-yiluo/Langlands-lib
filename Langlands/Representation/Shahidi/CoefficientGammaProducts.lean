import Langlands.Representation.Shahidi.CoefficientUntwistedProduct
import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.RankinSelberg.BlockShapeSmoothDualGamma
import Langlands.Representation.RankinSelberg.HighlyRamified.Duality
import Langlands.Representation.RankinSelberg.HighlyRamified.RankReduction
import Langlands.Representation.RankinSelberg.AdjacentRankUpperFamilyTransport
import Langlands.Representation.RankinSelberg.SmoothDualPairFactors
import Langlands.Representation.Whittaker.PadicCharacterIndependence

/-! # Comparing coefficients and gamma factors under a two-block induction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier :=
  localCoefficientGammaTopologicalRing T
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldGLGroup (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T).generalLinearTopologicalGroup d

/-- The rectangular comparison with the self-dual scalar intertwining
measure and one specified scalar measure for the two Jacquet graphs. -/
abbrev IsRectangularLeviGammaComparison {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier)
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (ω : F.Carrierˣ →* ℂˣ) : Prop :=
  IsLeviLocalCoefficientGammaComparison F ψ ν π ρ ω
    (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
    (rectangularMeasure νJ (m + 1) (n + 1))

private theorem isGeneric_smoothDual {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
    (hπ : IsGeneric ψ n π) :
    IsGeneric ψ n (smoothContragredient π) := by
  let e := inverseTransposeSmoothDualEquiv F π hπ.2.1 hπ.1
  have h := HighlyRamified.isGeneric_inverseTransposePullback F ψ π hπ
  exact (isGeneric_iff_of_equiv ψ n e).mp
    (((T).isGeneric_iff_character (inverseTransposePullback π) (ψ.scale (-1)) ψ).mp h)

private theorem comparison_iff_eq {a b : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier)
    {π : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V}
    {ρ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) W}
    (ω : F.Carrierˣ →* ℂˣ) (hπ : IsSmooth π) (hρ : IsSmooth ρ)
    {C G : RatFunc ℂ}
    (hC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ π ρ C)
    (hG : IsPadicSymmetricGammaFactor F ψ ν.val π (smoothContragredient ρ) G) :
    IsRectangularLeviGammaComparison F ψ ν νJ π ρ ω ↔ C = ((ω (-1) : ℂˣ) : ℂ) ^ (a + 1) • G := by
  constructor
  · rintro ⟨C', G', hC', hG', he⟩
    have h₁ := PadicField.TopologicalData.IsLeviShahidiLocalCoefficient.unique hπ hρ hC hC'
    have h₂ := hG'.unique hG
    exact h₁.trans (he.trans (congrArg (fun g : RatFunc ℂ => ((ω (-1) : ℂˣ) : ℂ) ^
      (a + 1) • g) h₂))
  · exact fun he => ⟨C, G, hC, hG, he⟩

variable {a b c : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) B C
local notation "D" => twoBlockShape b c

set_option maxHeartbeats 3200000 in
/-- The gamma factor with the smooth dual of the two-block product is the
product of the gamma factors with the two smooth block duals. -/
theorem exists_gammaFactor_twoBlock_smoothDual
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (hA : IsGeneric ψ a A.representation) (hB : IsGeneric ψ b B.representation)
    (hC : IsGeneric ψ c C.representation) :
    ∃ GB GC : RatFunc ℂ,
      IsPadicSymmetricGammaFactor F ψ ν.val A.representation (smoothContragredient B.representation)
        GB ∧
      IsPadicSymmetricGammaFactor F ψ ν.val A.representation (smoothContragredient C.representation)
        GC ∧
      IsPadicSymmetricGammaFactor F ψ ν.val A.representation
        (smoothContragredient (BC).representation) (GB * GC) := by
  let m : Fin 2 → ℕ := ![b, c]
  have hm : ∑ i, (m i + 1) = (b + 1 + c) + 1 := by
    simp [m, Fin.sum_univ_two, Nat.add_assoc]
  have hs (i : Fin 2) : (D).size i = m i + 1 := by
    fin_cases i <;> rfl
  let π := pairFamily B.representation C.representation
  let ρ (i : Fin 2) : Representation ℂ (GeneralLinear ((D).size i) F.Carrier) (SmoothDual (π i)) :=
    smoothContragredient (π i)
  let σ (i : Fin 2) : Representation ℂ (GeneralLinear (m i + 1) F.Carrier) (SmoothDual (π i)) :=
    hs i ▸ ρ i
  have ha (i : Fin 2) : IsAdmissible (π i) := by
    fin_cases i
    · exact hB.2.1
    · exact hC.2.1
  have hσ (i : Fin 2) : IsOfWhittakerType (m i) (standardCharacter ψ (m i)) (σ i) := by
    fin_cases i
    · exact isOfWhittakerType_of_isGeneric F (isGeneric_smoothDual F ψ B.representation hB)
    · exact isOfWhittakerType_of_isGeneric F (isGeneric_smoothDual F ψ C.representation hC)
  obtain ⟨G, hG, hProd⟩ := twoBlockGammaMultiplicativity.{uF, max uF uV, max uF uV}
    p F ψ ν a (b + 1 + c) m hm A.representation σ (isOfWhittakerType_of_isGeneric F hA) hσ
  let e := RankinSelberg.Padic.normalizedProductInducedEquiv_of_sizes F D m hs hm ρ σ
    (fun i => Representation.Equiv.refl _)
  let eDual := (T).normalizedProductSmoothDualEquiv D π ha
  refine ⟨G 0, G 1, hG 0, hG 1, ?_⟩
  exact (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl _)
    (eDual.trans e)).mpr (by simpa only [Fin.prod_univ_two] using hProd)

set_option maxHeartbeats 1200000 in
/-- The central character on the literal normalized product is the product
of the two inducing central characters. -/
theorem hasGLCentralCharacter_twoBlockProduct {ωB ωC : F.Carrierˣ →* ℂˣ}
    (hωB : Classification.HasGLCentralCharacter F.Carrier (b + 1) B.representation ωB)
    (hωC : Classification.HasGLCentralCharacter F.Carrier (c + 1) C.representation ωC) :
    Classification.HasGLCentralCharacter F.Carrier (b + 1 + c + 1) (BC).representation (ωB * ωC) := by
  have h (i : Fin 2) : Classification.HasScalarCharacter
      (pairFamily B.representation C.representation i) GeneralLinear.scalar (![ωB, ωC] i) := by
    fin_cases i
    · exact hωB
    · exact hωC
  have hp := (T).hasScalarCharacter_normalizedProductInduced D h
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  exact hp

private theorem sign_smul_product (ωB ωC : F.Carrierˣ →* ℂˣ) (n : ℕ) (GB GC : RatFunc ℂ) :
    ((((ωB * ωC) (-1) : ℂˣ) : ℂ) ^ n) • (GB * GC) =
      (((ωB (-1) : ℂˣ) : ℂ) ^ n • GB) * (((ωC (-1) : ℂˣ) : ℂ) ^ n • GC) := by
  simp only [MonoidHom.mul_apply, Units.val_mul, mul_pow, Algebra.smul_def, map_mul]
  ring

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
/-- If the comparison holds for the last factor, it holds against the
first factor of the pair exactly when it holds against their product. -/
theorem rectangularLeviGammaComparison_product_iff
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation) (hB : IsGeneric ψ b B.representation)
    (hC : IsGeneric ψ c C.representation) (hBC : IsGeneric ψ (b + 1 + c) (BC).representation)
    (ωB ωC : F.Carrierˣ →* ℂˣ)
    (hCompareC : IsRectangularLeviGammaComparison F ψ ν νJ A.representation C.representation ωC) :
    IsRectangularLeviGammaComparison F ψ ν νJ A.representation (BC).representation (ωB * ωC) ↔
      IsRectangularLeviGammaComparison F ψ ν νJ A.representation B.representation ωB := by
  have hex (n : ℕ) {W : Type (max uF uV)} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (hρ : IsGeneric ψ n ρ) :
      ∃ U : RatFunc ℂ, IsLeviRectangularLocalCoefficient F ψ ν.val νJ A.representation ρ U :=
    PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, max uF uV}
      T a n ψ hψ ν.val νJ νJ A W A.representation ρ hA hρ
  obtain ⟨CAB, hCAB⟩ := hex b B.representation hB
  obtain ⟨CAC, hCAC⟩ := hex c C.representation hC
  obtain ⟨CABC, hCABC⟩ := hex (b + 1 + c) (BC).representation hBC
  obtain ⟨GB, GC, hGB, hGC, hGBC⟩ := exists_gammaFactor_twoBlock_smoothDual.{uF, uV}
    F A B C ψ ν hA hB hC
  have heC := (comparison_iff_eq F ψ ν νJ ωC A.isSmooth C.isSmooth hCAC hGC).mp hCompareC
  have hneGC := HighlyRamified.gammaFactor_ne_zero_of_isGeneric F ψ ν hA
    (isGeneric_smoothDual F ψ C.representation hC) hGC
  have hneCAC : CAC ≠ 0 := by
    rw [heC, Algebra.smul_def]
    exact mul_ne_zero ((map_ne_zero (algebraMap ℂ (RatFunc ℂ))).2
      (pow_ne_zero _ (Units.ne_zero (ωC (-1))))) hneGC
  have hprod := firstPastPairCoefficient_multiplication_zero.{uF, uV} F A B C
    ψ ν νJ hψ hA hB hC hBC hCAB hCAC hCABC
  rw [comparison_iff_eq F ψ ν νJ (ωB * ωC) A.isSmooth (BC).isSmooth hCABC hGBC,
    comparison_iff_eq F ψ ν νJ ωB A.isSmooth B.isSmooth hCAB hGB, hprod,
    sign_smul_product, ← heC]
  exact ⟨mul_right_cancel₀ hneCAC, fun h => congrArg (· * CAC) h⟩

end Langlands.Shahidi
