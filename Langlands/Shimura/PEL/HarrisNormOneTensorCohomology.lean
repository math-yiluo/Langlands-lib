import Langlands.Algebra.CentralLieProjection
import Langlands.Shimura.PEL.HarrisNormOneConstituentCohomology
import Langlands.Shimura.PEL.HarrisNormOnePairComparison

/-! # Cancellation of the split scalar on a Harris constituent tensor module -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  {P : RealRepresentation.{u,v,w,h} D C}
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹)
  (hP : P.IsUnitaryOnNormOne) (V : P.NormOneUnitarySubspace)
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => D.harrisSplitScalarLieGenerator C
local notation "ρV" => (V.finiteSubrepresentation hχ hP).toRepresentation
local notation "πV" => V.finiteLie hχ hP
local notation "ρW" => D.coefficientKRepresentation C ρ
local notation "πW" => D.coefficientLie ρ
local notation "ι" => KottwitzReal.harrisNormOnePairInclusion D C

private theorem tensor_positiveRealScalar
    (hρ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) (r : positiveRealScalars) :
    ((ρV).tprod ρW) (z r) = 1 := by
  let c := scalarCentral σ r.val
  apply TensorProduct.ext'
  intro x y
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
  have hx : ρV (z r) x = ((χ c : ℂ)⁻¹) • x := by
    apply Subtype.ext
    apply Subtype.ext
    change P.linearAction c.val x.val.val = ((χ c : ℂ)⁻¹) • x.val.val
    rw [hχ c x.val.val, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hy : ρW (z r) y = (χ c : ℂ) • y := hρ c y
  rw [hx, hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero (χ c)), one_smul]

private theorem lie_splitScalar_eq_zero (X : D.complexLieAlgebra) : ⁅X, Z⁆ = 0 := by
  let φ := D.complexLieChartEquiv C
  apply φ.injective
  change φ ⁅X, Z⁆ = φ 0
  rw [φ.map_lie, map_zero]
  change ⁅φ X, φ (φ.symm (harrisSplitCentralLieGenerator n (E →+* ℝ)))⁆ = 0
  rw [φ.apply_symm_apply]
  apply HarrisLieAlgebra.ext
  · change (φ X).factor * 2 - 2 * (φ X).factor = 0
    rw [mul_comm (φ X).factor, sub_self]
  · change (φ X).matrices * 1 - 1 * (φ X).matrices = 0
    rw [mul_one, one_mul, sub_self]

private theorem splitScalarLie_dualActions
    (hdual : HasDualInfinitesimalCharacter D C ρ P) :
    ∃ c : ℂ, -(πW Z).dualMap = c • 1 ∧ P.lie Z = c • 1 := by
  let zU : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) :=
    ⟨UniversalEnvelopingAlgebra.ι ℂ Z,
      Langlands.Algebra.LieCasimir.ι_mem_center_of_lie_eq_zero Z (lie_splitScalar_eq_zero (C := C))⟩
  obtain ⟨c, hW, hV⟩ := hdual zU
  simp only [zU, UniversalEnvelopingAlgebra.lift_ι_apply] at hW hV
  exact ⟨c, hW, hV⟩

private theorem lieTensor_eq_zero_of_dualScalar
    {𝔤 M N : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M) (τ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ N) (X : 𝔤) {c : ℂ}
    (hπ : ∀ x, π X x = c • x) (hτ : -(τ X).dualMap = c • 1) :
    lieTensorRepresentation π τ X = 0 := by
  have hy (y : N) : τ X y = (-c) • y := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    have he := LinearMap.congr_fun (LinearMap.congr_fun hτ f) y
    change -(f (τ X y)) = c * f y at he
    simp only [map_sub, map_smul, smul_eq_mul, neg_mul, ← he, neg_neg, sub_self]
  apply TensorProduct.ext'
  intro x y
  rw [lieTensorRepresentation_tmul, LinearMap.zero_apply, hπ, hy,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, add_neg_cancel, zero_smul]

private theorem tensor_splitScalarLie
    (hdual : HasDualInfinitesimalCharacter D C ρ P) : lieTensorRepresentation πV πW Z = 0 := by
  obtain ⟨c, hW, hV⟩ := splitScalarLie_dualActions ρ hdual
  refine lieTensor_eq_zero_of_dualScalar πV πW Z (c := c) ?_ hW
  intro x
  apply Subtype.ext
  change P.lie Z x.val = c • x.val
  exact LinearMap.congr_fun hV x.val

/-- Relative cohomology after restricting both tensor factors to the multiplier-one pair. -/
abbrev normOnePairCohomology (q : ℕ) :=
  (harrisUnitaryStabilizerPair n (E →+* ℝ) C.distinguished).tensorCohomology
    (V := ↥(V.finiteSubrepresentation hχ hP).toSubmodule) (W := ℂ ⊗[L] W)
    ((ρV).comp (ι).groupHom) (LieHom.comp πV (ι).lieHom)
    ((ρW).comp (ι).groupHom) (LieHom.comp πW (ι).lieHom) q

/-- Inverse central characters and dual infinitesimal characters give the comparison
with multiplier-one relative cohomology for the constituent. -/
def normOnePairCohomologyEquiv
    (hρ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hdual : HasDualInfinitesimalCharacter D C ρ P) (q : ℕ) :
    V.relativeCohomology hχ hP ρ q ≃ₗ[ℂ] V.normOnePairCohomology hχ hP ρ q := by
  let e := D.harrisNormOneRelativeCohomologyEquiv C (Nat.zero_lt_of_lt C.rank_gt_one)
    (V := ↥(V.finiteSubrepresentation hχ hP).toSubmodule ⊗[ℂ] (ℂ ⊗[L] W))
    ((ρV).tprod ρW) (lieTensorRepresentation πV πW)
    (V.tensor_positiveRealScalar hχ hP ρ hρ) (V.tensor_splitScalarLie hχ hP ρ hdual) q
  exact e

end Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace
