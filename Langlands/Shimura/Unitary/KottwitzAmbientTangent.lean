import Langlands.Shimura.Unitary.KottwitzRegularTwistedGeometricTangent

/-! # Tangents transported by conjugation in the ambient unit algebra -/
noncomputable section

open NumberField
open Langlands.BaseChange Langlands.Global
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_comp
  changeCoefficients_tmul changeCoefficients_injective changeCoefficients_involution
  changeCoefficients_scalar changeCoefficients_eq_rTensor pointsMap_apply_apply)
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual KottwitzUnramified Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.UnitaryFundamentalLemma (unitConjugation_mul_apply
  unitConjugation_eq_self_iff commute_unitConjugation_iff)

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
set_option maxHeartbeats 1500000

set_option hygiene false in
local notation "Fp" => BaseField p
set_option hygiene false in
local notation "Ω" => PadicAlgCl p
set_option hygiene false in
local notation "P" R:max => (R ⊗[ℚ] A)
set_option hygiene false in
local notation "G" => LocalPoints σ (rationalPrimePlace p)
set_option hygiene false in
local notation "Geo" => GeometricPoints σ p
local notation "Ad" R:max => unitConjugationAlgEquiv (F := R)
variable {S : Type*} [Field S] [Algebra ℚ S] [Algebra Fp S] [IsScalarTower ℚ Fp S]

/-- Conjugation of the regular reference unit onto the target unit (the ordered norm
in the twisted case), with the target fixed by the twisted adjoint action. -/
structure AmbientConjugator (γ : G) (τ : S →ₐ[ℚ] S)
    (x y : σ.rationalInvolution.Points S) where
  unit : (P S)ˣ
  fixed : τ.comp (IsScalarTower.toAlgHom ℚ Fp S) = IsScalarTower.toAlgHom ℚ Fp S
  conj : (Ad S) unit (changeCoefficients (IsScalarTower.toAlgHom ℚ Fp S) γ.val.1.val) = y.val.1.val
  twist : (Ad S) x.val.1 (changeCoefficients τ y.val.1.val) = y.val.1.val

namespace AmbientConjugator

private theorem conjugations_agree {B : Type*} [Ring B] {L : Type*} [Field L] [Algebra L B]
    {q q' : Bˣ} {z : B} (he : (Ad L) q' z = (Ad L) q z)
    (hc : ∀ a b : B, Commute a z → Commute b z → Commute a b)
    {a : B} (ha : Commute a z) : (Ad L) q' a = (Ad L) q a := by
  let r := q⁻¹ * q'
  have hr : Commute r.val z := by
    apply (unitConjugation_eq_self_iff (R := L) r z).mp
    rw [show r = q⁻¹ * q' from rfl, unitConjugation_mul_apply, he,
      ← unitConjugation_mul_apply, inv_mul_cancel]
    simp [unitConjugationAlgEquiv_apply]
  have hq' : q' = q * r := by simp [r]
  rw [hq', unitConjugation_mul_apply, (unitConjugation_eq_self_iff r a).2 (hc _ _ hr ha)]

variable {γ : G} {τ : S →ₐ[ℚ] S} {x y : σ.rationalInvolution.Points S}
  (H : AmbientConjugator γ τ x y)
set_option hygiene false in
local notation "f" => IsScalarTower.toAlgHom ℚ Fp S
set_option hygiene false in
local notation "extA" => changeCoefficients (A := A) f
set_option hygiene false in
local notation "baseA" => changeCoefficients (A := A) (baseEmbedding p)

/-- Conjugate the unit coordinate and extend the multiplier coordinate. -/
def tangent (z : P Fp × Fp) : P S × S := ((Ad S) H.unit (extA z.1), f z.2)

variable (c) (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
include hγ

theorem twisted_fixed {a : P Fp} (ha : Commute a γ.val.1.val) :
    (Ad S) x.val.1 (changeCoefficients τ ((Ad S) H.unit (extA a))) = (Ad S) H.unit (extA a) := by
  let q := x.val.1 * Units.map (changeCoefficients (A := A) τ).toMonoidHom H.unit
  have hq (b : P Fp) : (Ad S) x.val.1 (changeCoefficients τ ((Ad S) H.unit (extA b))) =
      (Ad S) q (extA b) := by
    rw [show q = _ * _ from rfl, unitConjugation_mul_apply]
    apply congrArg ((Ad S) x.val.1)
    have hb : changeCoefficients τ (extA b) = extA b := by
      rw [← AlgHom.comp_apply, ← changeCoefficients_comp, H.fixed]
    simp only [unitConjugationAlgEquiv_apply, map_mul, hb]
    rfl
  rw [hq]
  apply conjugations_agree (z := extA γ.val.1.val) _ _ (ha.map (extA))
  · rw [← hq, H.conj, H.twist]
  · exact fun _ _ => commute_of_commute_changeCoefficients c hγ

variable (e : S →ₐ[ℚ] Ω) (he : e.comp f = baseEmbedding p)
    (g : Geo) (hg : g⁻¹ * σ.rationalInvolution.pointsMap e y * g = baseGeometricPoints γ)
include he hg

theorem geometric {a : P Fp} (ha : Commute a γ.val.1.val) :
    conjChangeCoefficients e g⁻¹ ((Ad S) H.unit (extA a)) = baseA a := by
  let : Algebra Fp Ω := (baseEmbedding p).toRingHom.toAlgebra
  let : IsScalarTower ℚ Fp Ω := IsScalarTower.of_algebraMap_eq fun s =>
    ((baseEmbedding p).commutes s).symm
  let q := (g⁻¹).val.1 * Units.map (changeCoefficients (A := A) e).toMonoidHom H.unit
  have hq (b : P Fp) : conjChangeCoefficients e g⁻¹ ((Ad S) H.unit (extA b)) =
      (Ad Ω) q (baseA b) := by
    rw [show q = _ * _ from rfl, unitConjugation_mul_apply]
    have hb : changeCoefficients e (extA b) = baseA b := by
      rw [← AlgHom.comp_apply, ← changeCoefficients_comp, he]
    simp only [conjChangeCoefficients_apply, unitConjugationAlgEquiv_apply, map_mul, hb]
    rfl
  rw [hq, unitConjugation_eq_self_iff]
  have hqγ : Commute q.val (baseA γ.val.1.val) := by
    apply (unitConjugation_eq_self_iff (R := Ω) _ _).mp
    rw [← hq, H.conj]
    exact congrArg (fun z : Geo => z.val.1.val) hg
  have hbmap : IsScalarTower.toAlgHom ℚ Fp Ω = baseEmbedding p := AlgHom.ext fun _ => rfl
  apply commute_of_commute_changeCoefficients c hγ <;> rw [hbmap]
  · exact hqγ
  · exact ha.map (baseA)

theorem forward {z : P Fp × Fp} (hz : IsCentralizerTangent (AlgHom.id ℚ Fp) γ z) :
    IsCentralizerTangent τ x (H.tangent z) ∧
      transportTangent e g (H.tangent z) = transportTangent (baseEmbedding p) (1 : Geo) z := by
  have ha : Commute z.1 γ.val.1.val := by
    have H' := hz.2.1
    rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] at H'
    exact H'.symm
  have h := H.geometric c hγ e he g hg ha
  refine ⟨⟨?_,?_,AlgHom.congr_fun H.fixed z.2⟩, ?_⟩
  · have hinj : Function.Injective (conjChangeCoefficients e g⁻¹) :=
      ((Ad Ω) (g⁻¹).val.1).injective.comp (changeCoefficients_injective e.injective)
    apply hinj
    rw [map_add, ← conjChangeCoefficients_involution, conjChangeCoefficients_algebraMap]
    change conjChangeCoefficients e g⁻¹ ((Ad S) H.unit (extA z.1)) +
      σ.rationalInvolution.baseChange Ω (conjChangeCoefficients e g⁻¹ ((Ad S) H.unit (extA z.1))) =
      algebraMap Ω (P Ω) (e (f z.2))
    rw [h, ← changeCoefficients_involution, ← map_add, hz.1, changeCoefficients_scalar,
      ← AlgHom.comp_apply, he]
  · exact x.val.1.mul_inv_eq_iff_eq_mul.mp (H.twisted_fixed c hγ ha)
  · rw [transportTangent_one]
    exact Prod.ext h (AlgHom.congr_fun he z.2)

end AmbientConjugator
end Langlands.Shimura.KottwitzLocal
