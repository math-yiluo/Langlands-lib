import Langlands.Shimura.PEL.HarrisNormOneTemperedExponential
import Langlands.Shimura.PEL.HarrisNormOneTemperedScalarTwist
import Langlands.Shimura.Unitary.HarrisPositiveSimilitudes
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology

/-! # The norm-one projection on archimedean pair data -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => harrisArchimedeanInvolution n I d
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₁" => normOneCompactStabilizer D C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "hn" => Nat.zero_lt_of_lt C.rank_gt_one
local notation "p" => harrisKInfinityUnitaryProjection n I d hn
local notation "j" => harrisUnitaryCompactInclusion n I d
local notation "P" => harrisPair n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d

/-- The real matrix chart of the Harris similitude group. -/
abbrev realGroupChart : AlgebraInvolution.Points σ ℝ ≃* HarrisRealGroup n I d :=
  C.realSimilitudesEquiv D.totallyRealBasis

local notation "e" => realGroupChart D C
private local instance : Fintype I := Fintype.ofFinite I

/-- In the Harris matrix chart the split-centre projection removes the
scalar Lie direction. -/
def normOnePairLieProjection : D.complexLieAlgebra →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I :=
  (harrisUnitaryLieProjection n I).comp (φ).toLieHom

private theorem realSimilitudesEquiv_scalarPoint (r : ℝˣ) :
    e (scalarPoint σ r) = harrisSplitCentralScalar n I d r := by
  apply Subtype.ext
  exact Prod.ext (Units.ext ((D.realMatrixEquiv C).commutes (r : ℝ))) rfl

private def unitaryCompactLift : Kc →* K∞ :=
  (κ).symm.toMonoidHom.comp j

/-- The unitary compact in matrix coordinates maps to the norm-one part of the
actual stabilizer. -/
def unitaryCompactToNormOne : Kc →* K₁ := by
  let f := (Subgroup.subtype K∞).comp (unitaryCompactLift D C)
  let f₁ := f.codRestrict (normOne σ) fun k => by
    change (multiplier σ (f k)) ^ 2 = 1
    have hm : (τ).multiplier (e (f k)) = multiplier σ (f k) :=
      C.realSimilitudesEquiv_multiplier D.totallyRealBasis (f k)
    have hf : e (f k) = (j k).val := congrArg Subtype.val ((κ).apply_symm_apply (j k))
    rw [← hm, hf]
    exact one_pow 2
  exact f₁.codRestrict K₁ fun k => (unitaryCompactLift D C k).prop

/-- Normalizing in the actual group and in the matrix chart gives the same
element of the compact part. -/
theorem unitaryCompactToNormOne_projection (k : K∞) :
    unitaryCompactToNormOne D C (p (κ k)) = normOneCompactProjection D C k := by
  apply Subtype.ext
  apply Subtype.ext
  apply (e).injective
  change e ((unitaryCompactLift D C (p (κ k))).val) =
    e ((scalarPoint σ (scale σ k.val))⁻¹ * k.val)
  have he : e ((unitaryCompactLift D C (p (κ k))).val) = (j (p (κ k))).val :=
    congrArg Subtype.val ((κ).apply_symm_apply _)
  have hr : harrisAbsMultiplierRoot n I d (κ k).val = scale σ k.val := by
    apply Units.ext
    change Real.sqrt |((τ).multiplier (e k.val) : ℝ)| =
      Real.sqrt |(multiplier σ k.val : ℝ)|
    exact congrArg (fun r : ℝˣ => Real.sqrt |(r : ℝ)|)
      (C.realSimilitudesEquiv_multiplier D.totallyRealBasis k.val)
  rw [he, map_mul, map_inv, realSimilitudesEquiv_scalarPoint,
    show (j (p (κ k))).val = (τ).unitaryInclusion (p (κ k)).val from rfl,
    harrisKInfinityUnitaryProjection_inclusion, hr]
  rfl

/-- The two matrix and algebra-coordinate presentations of the compact part
are isomorphic. -/
def normOneCompactChart : K₁ ≃* Kc where
  toFun k := p (κ (normOneCompactInclusion D C k))
  invFun := unitaryCompactToNormOne D C
  left_inv k := (unitaryCompactToNormOne_projection D C _).trans
    (normOneCompactProjection_inclusion D C k)
  right_inv k := by
    change p (κ (unitaryCompactLift D C k)) = k
    change p (κ ((κ).symm (j k))) = k
    rw [MulEquiv.apply_symm_apply, harrisKInfinityUnitaryProjection_compactInclusion]
  map_mul' k l := by
    rw [map_mul, map_mul, map_mul]

private theorem continuous_realGroupChart : Continuous (e) := by
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  have he : Continuous (D.realMatrixEquiv C) :=
    IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
  exact (((he.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The real matrix chart is a topological group isomorphism. -/
def realGroupChartHomeomorph : AlgebraInvolution.Points σ ℝ ≃ₜ* HarrisRealGroup n I d where
  toMulEquiv := e
  continuous_toFun := continuous_realGroupChart D C
  continuous_invFun := by
    let : TopologicalSpace B := moduleTopology ℝ B
    let : ContinuousAdd B := IsModuleTopology.toContinuousAdd ℝ B
    have : IsModuleTopology ℝ (I → Matrix (Fin n) (Fin n) ℂ) :=
      isModuleTopologyOfFiniteDimensional
    have he : Continuous (D.realMatrixEquiv C).symm :=
      IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).symm.toLinearMap
    exact (((he.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The matrix projection of the actual stabilizer to the unitary compact is
continuous in the real point topology. -/
theorem continuous_unitaryCompactProjection :
    Continuous (fun k : K∞ => p (κ k)) := by
  have hc : Continuous (fun k : K∞ => e k.val) :=
    (continuous_realGroupChart D C).comp continuous_subtype_val
  have hr := (continuous_harrisAbsMultiplierRoot n I d).comp hc
  have hnorm :=
    (((continuous_harrisSplitCentralScalar n I d).comp hr).inv.mul hc)
  have hu := continuous_fst.comp (continuous_subtype_val.comp hnorm)
  have he (k : K∞) := congrArg (fun g : HarrisRealGroup n I d => g.val.1)
    (harrisKInfinityUnitaryProjection_inclusion n I d hn (κ k))
  exact ((hu.congr fun k => (he k).symm).subtype_mk _).subtype_mk _

/-- The real group chart takes tangent curves of the actual stabilizer to
tangent curves of the matrix stabilizer. -/
theorem archimedeanTangent_chart {γ : ℝ → K∞} {x : D.complexLieAlgebra}
    (ht : (D.archimedeanPair C).IsTangent γ x) :
    (P).IsTangent (fun t => κ (γ t)) (φ x) := by
  obtain ⟨h0, X, rfl, hX⟩ := ht
  rw [D.complexLieChartEquiv_tmul C, one_smul]
  change IsHarrisTangent n I d (fun t => e (γ t).val) _
  refine ⟨?_, ?_, fun i a b => ?_⟩
  · change e (γ 0).val = 1
    rw [h0]
    exact map_one (e)
  · have hm (t : ℝ) : (τ).multiplier (e (γ t).val) = multiplier σ (γ t).val :=
      C.realSimilitudesEquiv_multiplier D.totallyRealBasis (γ t).val
    simp only [hm, HarrisLieAlgebra.factor_mk]
    have hγ0 : (γ 0).val = 1 := congrArg Subtype.val h0
    exact (hasDerivAt_multiplier_of_realElement D hγ0 X hX).ofReal_comp
  · let ℓ : B →ₗ[ℝ] ℂ :=
      (Matrix.entryLinearMap ℝ ℂ a b).comp
        ((LinearMap.proj i).comp (D.realMatrixEquiv C).toLinearMap)
    have hreal := (hX (Complex.reLm.comp ℓ)).ofReal_comp
    have himag := ((hX (Complex.imLm.comp ℓ)).ofReal_comp).mul_const Complex.I
    change HasDerivAt (fun t => (↑(ℓ (γ t).val.realElement).re : ℂ))
      (↑(ℓ (X : B)).re : ℂ) 0 at hreal
    change HasDerivAt (fun t => (↑(ℓ (γ t).val.realElement).im : ℂ) * Complex.I)
      ((↑(ℓ (X : B)).im : ℂ) * Complex.I) 0 at himag
    change HasDerivAt (fun t => ℓ (γ t).val.realElement) (ℓ (X : B)) 0
    simpa only [Pi.add_def, Complex.re_add_im] using hreal.add himag

/-- The Lie projection is compatible with normalization of every stabilizer
tangent curve. -/
theorem archimedeanTangent_unitaryProjection {γ : ℝ → K∞} {x : D.complexLieAlgebra}
    (ht : (D.archimedeanPair C).IsTangent γ x) :
    (Q).IsTangent (fun t => p (κ (γ t))) (normOnePairLieProjection D C x) :=
  harrisUnitaryTangent_projection hn (archimedeanTangent_chart D C ht)

/-- The norm-one Lie projection intertwines the adjoint actions in the two
coordinates. -/
theorem normOnePairLieProjection_ad (k : K∞) (x : D.complexLieAlgebra) :
    normOnePairLieProjection D C ((D.archimedeanPair C).ad k x) =
      (Q).ad (p (κ k)) (normOnePairLieProjection D C x) := by
  change (harrisUnitaryLieProjection n I)
      (φ ((D.archimedeanPair C).ad k x)) = _
  rw [D.complexLieChartEquiv_archimedeanAdjoint C]
  exact (harrisUnitaryPairProjection n I d hn).map_ad (κ k) (φ x)

end Langlands.Shimura.KottwitzReal
