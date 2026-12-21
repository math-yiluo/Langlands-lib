import Langlands.Endoscopy.LocalDuality.NormBoundary
import Langlands.Endoscopy.LocalDuality.QuadraticKappa
import Langlands.ClassFieldTheory.Global.TensorUnitNorm
import Langlands.GroupScheme.Rational.NormOneTorsionAffinePoints

/-! # A coordinate criterion for the quadratic norm boundary -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open ClassFieldTheory.Global.TensorUnitShapiro Langlands.Algebra
open scoped _root_.CategoryTheory.MonObj Classical TensorProduct

universe u

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "W" => WeilGm.groupScheme A E
local notation "T" => WeilGm.normOne A E
local notation "inc" => affinePointsTarget T (WeilGm.normOneι A E) R
local notation "units" => WeilGm.affineUnitsEquiv A E R

section
/-- The embedding coordinates of a point of the induced torus over the
separable closure. The embedding `τ` supplies the scalar tower. -/
def splitWeilPoint : affinePoints (W) R ≃* ((E →ₐ[F] K) → Kˣ) :=
  letI : Algebra E K := τ.toRingHom.toAlgebra
  letI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  (units).trans (unitEmbeddingEquiv F E K)

local notation "p" => splitWeilPoint F E K τ

theorem splitWeilPoint_smul (σ : K ≃ₐ[F] K) (w : affinePoints (W) R) (j : E →ₐ[F] K) :
    p (σ • w) j = σ • p w (σ.symm.toAlgHom.comp j) := by
  let : Algebra E K := τ.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  have he : units (σ • w) = tensorAction F E K σ (units w) :=
    WeilGm.affineUnitsEquiv_naturality A E (CommAlgCat.ofHom σ.toAlgHom) w
  change unitEmbeddingEquiv F E K (units (σ • w)) j = _
  rw [he]
  exact unitEmbeddingEquiv_action F E K σ _ j

include h₂ in
theorem splitWeilPoint_norm (w : affinePoints (W) R) {υ : E →ₐ[F] K} (hυ : υ ≠ τ) :
    tensorNormUnits F E K (units w) = p w υ * p w τ := by
  let : Algebra E K := τ.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hc : Fintype.card (E →ₐ[F] K) = 2 := (WeilGm.separableEmbedding_card F E K
    (WeilGm.separable_minpoly_splits F E K)).trans h₂
  have ha : ({υ, τ} : Finset (E →ₐ[F] K)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hυ, hc])
  rw [tensorNormUnits_eq_prod, ← ha, Finset.prod_pair hυ]
  rfl

end

local notation "p" => splitWeilPoint F E K τ

include h₂ in
theorem splitWeilPoint_ext (w v : affinePoints (W) R)
    (hn : tensorNormUnits F E K (units w) = tensorNormUnits F E K (units v))
    (he : p w τ = p v τ) : w = v := by
  apply (p).injective
  funext υ
  by_cases hu : υ = τ
  · subst υ
    exact he
  rw [splitWeilPoint_norm F E K h₂ τ w hu, splitWeilPoint_norm F E K h₂ τ v hu, he] at hn
  exact mul_right_cancel hn

/-- A lift of a rational unit with coordinate `1` at `τ` and the given
unit at the other embedding when the degree is two. -/
def quadraticNormLift (t : Fˣ) : affinePoints (W) R :=
  (p).symm (fun j => if j = τ then 1 else Units.map (algebraMap F K).toMonoidHom t)

local notation "l" => quadraticNormLift F E K τ

theorem splitWeilPoint_quadraticNormLift (t : Fˣ) (j : E →ₐ[F] K) :
    p (l t) j = if j = τ then 1 else Units.map (algebraMap F K).toMonoidHom t := by
  rw [quadraticNormLift, MulEquiv.apply_symm_apply]

include h₂ in
theorem quadraticNormLift_norm (t : Fˣ) :
    tensorNormUnits F E K (units (l t)) = (Units.map (algebraMap F K).toMonoidHom t) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hc : Fintype.card (E →ₐ[F] K) = 2 := (WeilGm.separableEmbedding_card F E K
    (WeilGm.separable_minpoly_splits F E K)).trans h₂
  have : Nontrivial (E →ₐ[F] K) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  obtain ⟨υ, hu⟩ := exists_ne τ
  rw [splitWeilPoint_norm F E K h₂ τ _ hu]
  simp [splitWeilPoint_quadraticNormLift, hu]

private theorem smul_rational (F K : Type u) [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (t : Fˣ) :
    σ • (Units.map (algebraMap F K).toMonoidHom t) = Units.map (algebraMap F K).toMonoidHom t :=
  Units.ext (σ.commutes t)

theorem quadraticNormLift_boundary (t : Fˣ) (σ : K ≃ₐ[F] K) :
    p ((l t)⁻¹ * (σ • l t)) τ = if σ.symm.toAlgHom.comp τ = τ then 1
        else Units.map (algebraMap F K).toMonoidHom t := by
  rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, splitWeilPoint_smul,
    splitWeilPoint_quadraticNormLift, splitWeilPoint_quadraticNormLift]
  rw [ite_eq_left (show τ = τ from rfl), inv_one, one_mul]
  split
  · exact smul_one _
  · exact smul_rational F K σ t

omit [IsSepClosure F K] in
theorem tensorNormUnits_normOne (x : affinePoints (T) R) :
    tensorNormUnits F E K (units (inc x)) = 1 := by
  rw [← WeilGm.norm_affineUnits (F := F) (B := E) R (inc x)]
  have h := (kernelPointsEquiv (WeilGm.norm A E) _ x).property
  change inc x ≫ (WeilGm.norm A E).hom.hom = 1 at h
  rw [h, map_one]

include h₂ in
theorem isNormBoundary_of_splitWeilPoint (t : Fˣ) (c : NormOneH1 F E K)
    (z : Cocycle (K ≃ₐ[F] K) (affinePoints (T) R)) (hz : IsLocallyConstant z.val)
    (hc : Quotient.mk _ z = c.val)
    (he : ∀ σ : K ≃ₐ[F] K,
      p (inc (z.val σ)) τ = if σ.symm.toAlgHom.comp τ = τ then 1
        else Units.map (algebraMap F K).toMonoidHom t) :
    IsNormBoundary F E K t c := by
  refine ⟨l t, quadraticNormLift_norm F E K h₂ τ t, z, hz, hc, fun σ => ?_⟩
  apply splitWeilPoint_ext F E K h₂ τ
  · have hσ : units (σ • l t) = tensorAction F E K σ (units (l t)) :=
      WeilGm.affineUnitsEquiv_naturality A E (CommAlgCat.ofHom σ.toAlgHom) _
    rw [tensorNormUnits_normOne, map_mul, map_inv, hσ, map_mul, map_inv,
      tensorNormUnits_action, quadraticNormLift_norm F E K h₂ τ, smul_rational, inv_mul_cancel]
  · rw [he, quadraticNormLift_boundary]

end Langlands.Endoscopy.LocalDuality
