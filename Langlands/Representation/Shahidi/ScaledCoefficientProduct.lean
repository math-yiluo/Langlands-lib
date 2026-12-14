import Langlands.Representation.Shahidi.CoefficientGammaProducts

/-! # Multiplication with a scalar in the signed comparison -/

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
private theorem isGeneric_smoothDual {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
    (hπ : IsGeneric ψ n π) :
    IsGeneric ψ n (smoothContragredient π) := by
  let e := inverseTransposeSmoothDualEquiv F π hπ.2.1 hπ.1
  have h := HighlyRamified.isGeneric_inverseTransposePullback F ψ π hπ
  exact (isGeneric_iff_of_equiv ψ n e).mp
    (((T).isGeneric_iff_character (inverseTransposePullback π) (ψ.scale (-1)) ψ).mp h)

section Scalar

variable {a b : ℕ} {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (π : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V)
  (ρ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) W) (ω : F.Carrierˣ →* ℂˣ)

/-- The signed comparison with a prescribed scalar, using self-dual measures throughout. -/
def HasLeviComparisonScalar (t : ℂ) : Prop :=
  ∃ C G : RatFunc ℂ, IsLeviRectangularLocalCoefficient F ψ ν.val ν.val π ρ C ∧
    IsPadicSymmetricGammaFactor F ψ ν.val π (smoothContragredient ρ) G ∧
    C = t • ((ω (-1) : ℂ) ^ (a + 1) • G)

@[simp] theorem hasLeviComparisonScalar_one :
    HasLeviComparisonScalar F ψ ν π ρ ω 1 ↔ IsRectangularLeviGammaComparison F ψ ν ν.val π ρ ω := by
  simp only [HasLeviComparisonScalar, one_smul]
  rfl

variable {π ρ}

theorem hasLeviComparisonScalar_iff (hπ : IsSmooth π) (hρ : IsSmooth ρ)
    {C G : RatFunc ℂ} (hC : IsLeviRectangularLocalCoefficient F ψ ν.val ν.val π ρ C)
    (hG : IsPadicSymmetricGammaFactor F ψ ν.val π (smoothContragredient ρ) G) (t : ℂ) :
    HasLeviComparisonScalar F ψ ν π ρ ω t ↔ C = t • ((ω (-1) : ℂ) ^ (a + 1) • G) := by
  constructor
  · rintro ⟨C', G', hC', hG', he⟩
    rw [PadicField.TopologicalData.IsLeviShahidiLocalCoefficient.unique hπ hρ hC hC', ← hG'.unique hG]
    exact he
  · exact fun he => ⟨C, G, hC, hG, he⟩

theorem leviComparisonScalar_unique (hπ : IsGeneric ψ a π) (hρ : IsGeneric ψ b ρ)
    {t u : ℂ} (ht : HasLeviComparisonScalar F ψ ν π ρ ω t)
    (hu : HasLeviComparisonScalar F ψ ν π ρ ω u) : t = u := by
  obtain ⟨C, G, hC, hG, he⟩ := ht
  have he' := (hasLeviComparisonScalar_iff F ψ ν ω hπ.2.1.1 hρ.2.1.1 hC hG u).mp hu
  have hneG := HighlyRamified.gammaFactor_ne_zero_of_isGeneric F ψ ν hπ
    (isGeneric_smoothDual F ψ ρ hρ) hG
  have hne : (ω (-1) : ℂ) ^ (a + 1) • G ≠ 0 :=
    smul_ne_zero (pow_ne_zero _ (ω (-1)).ne_zero) hneG
  exact smul_left_injective ℂ hne (he.symm.trans he')

end Scalar

variable {a b c : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) B C
private theorem sign_smul_product (ωB ωC : F.Carrierˣ →* ℂˣ) (n : ℕ) (GB GC : RatFunc ℂ) :
    ((((ωB * ωC) (-1) : ℂˣ) : ℂ) ^ n) • (GB * GC) =
      (((ωB (-1) : ℂˣ) : ℂ) ^ n • GB) * (((ωC (-1) : ℂˣ) : ℂ) ^ n • GC) := by
  simp only [MonoidHom.mul_apply, Units.val_mul, mul_pow, Algebra.smul_def, map_mul]
  ring

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (hψ : F.canonicalTopologicalData.additiveConductor ψ = 0)
  (hA : IsGeneric ψ a A.representation) (hB : IsGeneric ψ b B.representation)
  (hC : IsGeneric ψ c C.representation) (hBC : IsGeneric ψ (b + 1 + c) (twoBlockProductSmoothRep F (m := b) (n := c) B C).representation)
  (ωB ωC : F.Carrierˣ →* ℂˣ)

include hψ hA hB hC hBC

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
/-- The scalar for a generic product is the product of the two comparison scalars. -/
theorem leviComparisonScalar_product {t u : ℂ}
    (ht : HasLeviComparisonScalar F ψ ν A.representation B.representation ωB t)
    (hu : HasLeviComparisonScalar F ψ ν A.representation C.representation ωC u) :
    HasLeviComparisonScalar F ψ ν A.representation (BC).representation (ωB * ωC) (t * u) := by
  have hex (n : ℕ) {W : Type (max uF uV)} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (hρ : IsGeneric ψ n ρ) :
      ∃ U : RatFunc ℂ, IsLeviRectangularLocalCoefficient F ψ ν.val ν.val A.representation ρ U :=
    PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, max uF uV}
      T a n ψ hψ ν.val ν.val ν.val A W A.representation ρ hA hρ
  obtain ⟨CAB, hCAB⟩ := hex b B.representation hB
  obtain ⟨CAC, hCAC⟩ := hex c C.representation hC
  obtain ⟨CABC, hCABC⟩ := hex (b + 1 + c) (BC).representation hBC
  obtain ⟨GB, GC, hGB, hGC, hGBC⟩ := exists_gammaFactor_twoBlock_smoothDual.{uF, uV}
    F A B C ψ ν hA hB hC
  have hprod := firstPastPairCoefficient_multiplication_zero.{uF, uV} F A B C
    ψ ν ν.val hψ hA hB hC hBC hCAB hCAC hCABC
  have heB := (hasLeviComparisonScalar_iff F ψ ν ωB A.isSmooth B.isSmooth hCAB hGB t).mp ht
  have heC := (hasLeviComparisonScalar_iff F ψ ν ωC A.isSmooth C.isSmooth hCAC hGC u).mp hu
  rw [hasLeviComparisonScalar_iff F ψ ν (ωB * ωC) A.isSmooth (BC).isSmooth hCABC hGBC,
    hprod, sign_smul_product, heB, heC, smul_mul_assoc, mul_smul_comm, mul_smul]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
/-- Cancel an exactly normalized factor on the left of the second inducing product. -/
theorem leviComparisonScalar_of_product_left {u : ℂ}
    (ht : IsRectangularLeviGammaComparison F ψ ν ν.val A.representation B.representation ωB)
    (hu : HasLeviComparisonScalar F ψ ν A.representation (BC).representation (ωB * ωC) u) :
    HasLeviComparisonScalar F ψ ν A.representation C.representation ωC u := by
  have hex (n : ℕ) {W : Type (max uF uV)} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (hρ : IsGeneric ψ n ρ) :
      ∃ U : RatFunc ℂ, IsLeviRectangularLocalCoefficient F ψ ν.val ν.val A.representation ρ U :=
    PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, max uF uV}
      T a n ψ hψ ν.val ν.val ν.val A W A.representation ρ hA hρ
  obtain ⟨CAB, hCAB⟩ := hex b B.representation hB
  obtain ⟨CAC, hCAC⟩ := hex c C.representation hC
  obtain ⟨CABC, hCABC⟩ := hex (b + 1 + c) (BC).representation hBC
  obtain ⟨GB, GC, hGB, hGC, hGBC⟩ := exists_gammaFactor_twoBlock_smoothDual.{uF, uV}
    F A B C ψ ν hA hB hC
  have hprod := firstPastPairCoefficient_multiplication_zero.{uF, uV} F A B C
    ψ ν ν.val hψ hA hB hC hBC hCAB hCAC hCABC
  have heB := (hasLeviComparisonScalar_iff F ψ ν ωB A.isSmooth B.isSmooth hCAB hGB 1).mp
    ((hasLeviComparisonScalar_one F ψ ν _ _ _).mpr ht)
  rw [one_smul] at heB
  have hneGB := HighlyRamified.gammaFactor_ne_zero_of_isGeneric F ψ ν hA
    (isGeneric_smoothDual F ψ B.representation hB) hGB
  have hne : CAB ≠ 0 := by
    rw [heB]
    exact smul_ne_zero (pow_ne_zero _ (ωB (-1)).ne_zero) hneGB
  rw [hasLeviComparisonScalar_iff F ψ ν (ωB * ωC) A.isSmooth (BC).isSmooth hCABC hGBC,
    hprod, sign_smul_product, ← heB, ← mul_smul_comm] at hu
  exact (hasLeviComparisonScalar_iff F ψ ν ωC A.isSmooth C.isSmooth hCAC hGC u).mpr
    (mul_left_cancel₀ hne hu)

end Langlands.Shahidi
