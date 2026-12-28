import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusAction
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetOriginGaloisComparison
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # The reduction of the full fixer is fixed by twisted Frobenius -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W}
  {Γ : GeometricGrading t v w} (M : C.OriginModel Γ.S)

local notation "K" => SeparableClosure F

/-- Corrected Frobenius on integral sections reduces to twisted Frobenius. -/
theorem Chart.OriginModel.reduce_conj_frobenius (ht : C.Realizes t) (hv : t.Position v)
    (hΓ : Γ.Standard) {σ : Gal(K/F)} (hσ : (frobeniusOperator k).RealizedBy B σ)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (x y : M.model.integralSections) (hy : M.IsGaloisImage σ (C.originCorrection h σ) x y) :
    M.reduce y = Γ.twistPoints (arithmeticFrobenius k • M.reduce x) := by
  have hstable := M.exists_isGaloisImage ht hσ hv hh
  have htorus := M.exists_isGaloisImage_torus ht hσ h Γ.twistedFrobeniusHom hΓ.frobenius
  exact M.reduce_of_isGaloisImage σ (C.originCorrection h σ) hstable Γ.twistedFrobeniusHom
    (M.adjoint_reduce_conj_frobenius ht hv hσ hh) htorus x y hy

/-- Every shifted reduction of a rational fixer point is fixed by twisted Frobenius. -/
theorem originFrobeniusFixed : OriginFrobeniusFixedStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N _ _ _ ht hv _ Γ hΓ M h hle hh g
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B (frobeniusOperator k)
  obtain ⟨x, hx, hfix⟩ := M.exists_fixer_section_corrected hle g σ
  rw [← hx]
  exact (M.reduce_conj_frobenius ht hv hΓ hσ hh x x hfix).symm

end Langlands.Endoscopy.Weighted.Facet
