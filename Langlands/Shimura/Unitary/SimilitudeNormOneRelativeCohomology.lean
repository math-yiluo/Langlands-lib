import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Representation.Archimedean.RelativeCohomologyRestrictionNaturality

/-! # Norm-one restriction of the actual archimedean relative complex -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean.HarishChandraPair KottwitzReal
open AlgebraInvolution

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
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
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)

private theorem complexLieChartEquiv_mem_kAlgebra (X : D.complexLieAlgebra) :
    φ X ∈ (Pₘ).kAlgebra ↔ X ∈ (P).kAlgebra := by
  change φ X ∈ harrisKAlgebra n I d ↔ X ∈ D.complexArchimedeanCentralizerLie C
  rw [← D.complexLieChartEquiv_map_centralizer C]
  constructor
  · rintro ⟨Y, hY, he⟩
    exact (φ).injective he ▸ hY
  · exact fun h => ⟨X, h, rfl⟩

/-- The norm-one pair includes in the actual archimedean pair via the matrix chart. -/
def actualUnitaryPairInclusion : (Q).RelativePairHom P where
  groupHom := (κ).symm.toMonoidHom.comp (ιₘ).groupHom
  lieHom := (φ).symm.toLieHom.comp (ιₘ).lieHom
  map_kAlgebra X hX := (complexLieChartEquiv_mem_kAlgebra D C _).mp
    (by simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
      using (ιₘ).map_kAlgebra X hX)
  map_ad k X := by
    apply (φ).injective
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [D.complexLieChartEquiv_archimedeanAdjoint C, MulEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
    exact (ιₘ).map_ad k X

variable (hn : 0 < n)

/-- The projection removes the positive scalar in the actual archimedean pair. -/
def actualUnitaryPairProjection : (P).RelativePairHom Q where
  groupHom := ((pₘ hn).groupHom).comp (κ).toMonoidHom
  lieHom := ((pₘ hn).lieHom).comp (φ).toLieHom
  map_kAlgebra X hX := (pₘ hn).map_kAlgebra (φ X)
    ((complexLieChartEquiv_mem_kAlgebra D C X).mpr hX)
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

/-- The real scalar generator maps to the scalar generator in matrix coordinates. -/
theorem complexLieChartEquiv_positiveRealScalarLie :
    φ Z = harrisSplitCentralLieGenerator n I := by
  rw [D.complexLieChartEquiv_tmul C, one_smul,
    D.lieMultiplier_positiveRealScalarLieGenerator, Complex.ofReal_ofNat]
  apply HarrisLieAlgebra.ext
  · rfl
  · exact map_one (D.realMatrixEquiv C)

local notation "ι" => D.actualUnitaryPairInclusion C
local notation "p" => D.actualUnitaryPairProjection C hn

/-- The actual norm-one projection changes a complex Lie element by its scalar component. -/
theorem sub_actualUnitaryLieProjection_eq_smul (X : D.complexLieAlgebra) :
    X - (ι).lieHom ((p).lieHom X) = ((φ X).factor / 2) • Z := by
  apply (φ).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [map_sub, map_smul, D.complexLieChartEquiv_positiveRealScalarLie C]
  change φ X - φ ((φ).symm ((ιₘ).lieHom ((pₘ hn).lieHom (φ X)))) = _
  rw [LieEquiv.apply_symm_apply]
  exact harrisLie_sub_unitaryProjection n I (φ X)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
  (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Restriction to the norm-one pair is a cohomology equivalence if the
positive split scalar and its Lie generator both act trivially. -/
def actualUnitaryRelativeCohomologyEquiv
    (hρ : ∀ r : positiveRealScalars, ρ (z r) = 1)
    (hπ : π Z = 0) (i : ℕ) :
    (P).cohomology ρ π i ≃ₗ[ℂ]
      (Q).cohomology (ρ.comp (ι).groupHom) (π.comp (ι).lieHom) i := by
  refine cohomologyEquivOfSplitProjection p ?_ ?_ ι (fun _ => rfl) (fun _ => rfl) ?_ ?_ i
  · intro k
    let r := harrisAbsMultiplierRoot n I d (κ k).val
    let rpos : positiveRealScalars :=
      ⟨r, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
    have h : (ι).groupHom ((p).groupHom k) * z rpos = k := by
      apply (κ).injective
      rw [_root_.map_mul, chart_positiveRealScalar D C]
      change κ ((κ).symm ((ιₘ).groupHom ((pₘ hn).groupHom (κ k)))) * _ = κ k
      rw [MulEquiv.apply_symm_apply]
      exact harrisKInfinity_compact_mul_scalar n I d hn (κ k)
    have he := congrArg ρ h
    rw [_root_.map_mul, hρ rpos, mul_one] at he
    exact he.symm
  · intro X
    have he := congrArg π (D.sub_actualUnitaryLieProjection_eq_smul C hn X)
    rw [map_sub, map_smul, hπ, smul_zero] at he
    exact sub_eq_zero.mp he
  · intro X
    change (pₘ hn).lieHom (φ ((φ).symm ((ιₘ).lieHom X))) = X
    rw [LieEquiv.apply_symm_apply]
    exact harrisUnitaryLieProjection_inclusion n I X
  · intro X
    apply (complexLieChartEquiv_mem_kAlgebra D C _).mp
    rw [map_sub]
    change φ X - φ ((φ).symm ((ιₘ).lieHom ((pₘ hn).lieHom (φ X)))) ∈ (Pₘ).kAlgebra
    rw [LieEquiv.apply_symm_apply]
    change φ X - harrisUnitaryLieInclusion n I (harrisUnitaryLieProjection n I (φ X)) ∈
      harrisKAlgebra n I d
    rw [harrisLie_sub_unitaryProjection]
    apply (harrisKAlgebra n I d).smul_mem
    change (1 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 1
    rw [one_mul, mul_one]

end Langlands.Shimura.CentralSimpleUnitaryData
