import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK

/-! # Norm-one comparison for the Harris archimedean pair -/

noncomputable section

open Algebra NumberField
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "φ" => D.complexLieChartEquiv C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "P" => D.archimedeanPair C
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "Pₘ" => harrisPair n I d
local notation "ιₘ" => harrisUnitaryPairInclusion n I d
local notation "pₘ" => harrisUnitaryPairProjection n I d
local notation "z" => D.positiveRealScalarStabilizer C

/-- The positive split scalar Lie generator in the actual archimedean Lie algebra. -/
def harrisSplitScalarLieGenerator : D.complexLieAlgebra :=
  (φ).symm (harrisSplitCentralLieGenerator n I)

variable (hn : 0 < n)

/-- The projection to the multiplier-one pair removes the positive split scalar. -/
def harrisNormOnePairProjection : (P).RelativePairHom Q where
  groupHom := ((pₘ hn).groupHom).comp (κ).toMonoidHom
  lieHom := ((pₘ hn).lieHom).comp (φ).toLieHom
  map_kAlgebra X hX := (pₘ hn).map_kAlgebra (φ X) ((KottwitzReal.complexLieChartEquiv_mem_kAlgebra D C X).mpr hX)
  map_ad k X := by
    change (pₘ hn).lieHom (φ ((P).ad k X)) =
      (Q).ad ((pₘ hn).groupHom (κ k)) ((pₘ hn).lieHom (φ X))
    rw [D.complexLieChartEquiv_archimedeanAdjoint C]
    exact (pₘ hn).map_ad (κ k) (φ X)

private theorem chart_positiveRealScalar (r : positiveRealScalars) :
    κ (z r) = ⟨harrisSplitCentralScalar n I d r.val, harrisSplitCentralScalar_mem n I d r.val⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (D.realMatrixEquiv C).commutes (r.val : ℝ)
  · rfl

local notation "ι" => KottwitzReal.harrisNormOnePairInclusion D C
local notation "p" => D.harrisNormOnePairProjection C hn
local notation "Z" => D.harrisSplitScalarLieGenerator C

private theorem sub_normOneLieProjection_eq_smul (X : D.complexLieAlgebra) :
    X - (ι).lieHom ((p).lieHom X) = ((φ X).factor / 2) • Z := by
  apply (φ).injective
  rw [map_sub, map_smul]
  change φ X - φ ((φ).symm ((ιₘ).lieHom ((pₘ hn).lieHom (φ X)))) =
    ((φ X).factor / 2) • φ ((φ).symm (harrisSplitCentralLieGenerator n I))
  simp only [LieEquiv.apply_symm_apply]
  exact harrisLie_sub_unitaryProjection n I (φ X)

variable {V : Type a} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
  (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Restriction to the multiplier-one pair gives a cohomology equivalence when the positive
split scalar group and its Lie generator act trivially on the coefficients. -/
def harrisNormOneRelativeCohomologyEquiv
    (hρ : ∀ r : positiveRealScalars, ρ (z r) = 1)
    (hπ : π Z = 0) (q : ℕ) :
    (P).cohomology ρ π q ≃ₗ[ℂ]
      (Q).cohomology (ρ.comp (ι).groupHom) (π.comp (ι).lieHom) q := by
  refine cohomologyEquivOfSplitProjection p ?_ ?_ ι (fun _ => rfl) (fun _ => rfl) ?_ ?_ q
  · intro k
    let r : positiveRealScalars :=
      ⟨harrisAbsMultiplierRoot n I d (κ k).val, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
    have h : (ι).groupHom ((p).groupHom k) * z r = k := by
      apply (κ).injective
      rw [_root_.map_mul, chart_positiveRealScalar D C]
      change κ ((κ).symm ((ιₘ).groupHom ((pₘ hn).groupHom (κ k)))) * _ = κ k
      rw [MulEquiv.apply_symm_apply]
      exact harrisKInfinity_compact_mul_scalar n I d hn (κ k)
    have he := congrArg ρ h
    rw [_root_.map_mul, hρ r, mul_one] at he
    exact he.symm
  · intro X
    have he := congrArg π (sub_normOneLieProjection_eq_smul D C hn X)
    rw [map_sub, map_smul, hπ, smul_zero] at he
    exact sub_eq_zero.mp he
  · intro X
    change (pₘ hn).lieHom (φ ((φ).symm ((ιₘ).lieHom X))) = X
    rw [LieEquiv.apply_symm_apply]
    exact harrisUnitaryLieProjection_inclusion n I X
  · intro X
    rw [sub_normOneLieProjection_eq_smul D C hn]
    apply (P).kAlgebra.smul_mem
    apply (KottwitzReal.complexLieChartEquiv_mem_kAlgebra D C Z).mp
    rw [harrisSplitScalarLieGenerator, LieEquiv.apply_symm_apply]
    change (1 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 1
    rw [one_mul, mul_one]

end Langlands.Shimura.CentralSimpleUnitaryData
