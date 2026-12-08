import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Langlands.Shimura.PEL.HarrisShelstadEllipticDiagonalization
import Langlands.Shimura.Unitary.SignatureRankOneNormalRepresentative

/-! # Normal matrix representatives of semisimple Harris points -/

noncomputable section

open Algebra NumberField Matrix
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => pointMatrices D C

/-- A semisimple real Harris point admits a conjugate with normal distinguished matrix,
using a real conjugator of multiplier one. -/
def HarrisSemisimpleNormalRepresentativeStatement : Prop :=
  ∀ γ : G, IsSemisimple D C γ →
    ∃ q : G, multiplier σ q = 1 ∧ IsStarNormal (P (q⁻¹ * γ * q) C.distinguished)

private theorem isStarNormal_pointMatrices_unitaryConj (γ : G) (k : PlacewiseUnitary D C)
    (τ : E →+* ℝ)
    (h : IsStarNormal (((k τ)⁻¹).val.val * P γ τ * (k τ).val.val)) :
    IsStarNormal (P ((unitaryPointHom D C k)⁻¹ * γ * unitaryPointHom D C k) τ) := by
  rw [← (unitaryPointHom D C).map_inv k, pointMatrices_mul_apply, pointMatrices_mul_apply,
    pointMatrices_unitaryPointHom, pointMatrices_unitaryPointHom, Pi.inv_apply]
  exact h

theorem harrisSemisimpleNormalRepresentative : HarrisSemisimpleNormalRepresentativeStatement D C := by
  intro γ hγ
  by_cases hell : IsElliptic D C γ
  · obtain ⟨q, hq, d, hd⟩ := harrisMultiplierOneEllipticDiagonalization D C γ hγ hell
    refine ⟨q, hq, ?_⟩
    rw [hd C.distinguished]
    constructor
    change (diagonal (d C.distinguished))ᴴ * diagonal (d C.distinguished) =
      diagonal (d C.distinguished) * (diagonal (d C.distinguished))ᴴ
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · let τ := C.distinguished
    let c : ℝ := multiplier σ γ
    have hsign : (if τ = C.distinguished then n - 1 else n) = n - 1 :=
      ite_eq_left (show τ = C.distinguished from rfl)
    have hsim : (P γ τ)ᴴ * signatureMatrix n (n - 1) * P γ τ =
        (c : ℂ) • signatureMatrix n (n - 1) := by
      have h := conjTranspose_pointMatrices_similitude D C γ τ
      rwa [hsign] at h
    obtain ⟨q, hq⟩ := signatureRankOneNonEllipticNormalRepresentative n (P γ τ) c
      (multiplier σ γ).ne_zero hsim (hγ τ)
      (exists_root_distinguished_of_not_isElliptic D C hγ hell)
    let qτ : signatureUnitary n (if τ = C.distinguished then n - 1 else n) :=
      ⟨q.val, by rw [hsign]; exact q.property⟩
    let k : PlacewiseUnitary D C := Pi.mulSingle τ qτ
    have hk : k τ = qτ :=
      Pi.mulSingle_eq_same (M := fun t => signatureUnitary n
        (if t = C.distinguished then n - 1 else n)) τ qτ
    refine ⟨unitaryPointHom D C k, multiplier_unitaryPointHom D C k,
      isStarNormal_pointMatrices_unitaryConj D C γ k τ ?_⟩
    rw [hk]
    exact hq

end Langlands.Shimura.KottwitzReal
