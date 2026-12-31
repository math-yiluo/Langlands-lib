import Langlands.Endoscopy.Weighted.FacetHeightLawAssembly
import Langlands.Endoscopy.Weighted.FacetGradeKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeProof
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetFrobeniusDescentProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof
import Langlands.Endoscopy.Weighted.FacetOriginKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof

/-! # Normalized volumes from the images of the residual actions -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard Langlands.Ngo.Nonstandard

universe i x y r u u' w

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    {t : Transport R k} {v₀ v : ToralPoint D ℚ}

/-- The order of the joint image on all grades divided by the square root
of the cardinality of the depth-zero grade. For a finite residue field
the ratio of two such factors computes the normalized volume. -/
noncomputable def Residual.volumeFactor (Z : Residual t v) : ℝ :=
  Nat.card Z.gradePerm.range / Real.sqrt (Nat.card (t.grade v 0))

variable [Finite k]

private theorem sqrt_grade_card_pos (t : Transport R k) (v : ToralPoint D ℚ) :
    0 < Real.sqrt (Nat.card (t.grade v 0)) := by
  have : Finite (t.grade v 0) := finiteGrade t v 0
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

theorem Residual.volumeFactor_pos (Z : Residual t v) : 0 < Z.volumeFactor := by
  have : Finite Z.gradePerm.range := (Set.finite_range Z.gradePerm).to_subtype
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (sqrt_grade_card_pos t v)

namespace Inherited.At

variable {I S : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
    {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}

/-- Any reduction at the special position supplies the denominator
for the volume normalized by the special compact. -/
theorem volume_eq_div (U : Y.At Z) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hv : t.Position v) {M : Residual t v₀} (L : Y.f.Reduction M) :
    U.volume = Z.volumeFactor / M.volumeFactor := by
  rw [eq_div_iff M.volumeFactor_pos.ne', Residual.volumeFactor, Residual.volumeFactor,
    ← mul_div_assoc, div_eq_div_iff (sqrt_grade_card_pos t v₀).ne' (sqrt_grade_card_pos t v).ne',
    mul_assoc]
  exact U.volume_mul_card gradeKernelVolume gradeKernelOpen hp hr h₀ hv L

private theorem baseReduction : GeometricReductionStatement.{i,x,y,r,u} :=
  geometricReduction_of_fixer (geometricFixerReduction_of_point
    (geometricPointReduction_of_origin originModelExistence shiftExistence
      originFixerIntegral originInertiaFixed originFrobeniusFixed originEquivariant
      originKernelOpen (originSurjective_of_parameters OriginFibre.tameParametersStatement)))

/-- The volume comparison of `HeightLawStatement`. The two normalizations
use reductions onto the same residual group at the special position. -/
theorem volume_eq (U : Y.At Z) (U' : Y'.At Z) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hv : t.Position v) : U.volume = U'.volume := by
  have ht := specialTameStatement hp hr Y.words Y.realizes h₀ Y.base.special
  obtain ⟨Γ, hΓ⟩ := standardGeometricGrading hp hr Y.words Y.realizes h₀ ht
  obtain ⟨M, L, hL⟩ := geometricDescent hp hr Y.words Y.realizes h₀ ht Γ
  obtain ⟨B₀⟩ := baseReduction hp hr Y.words Y.realizes h₀ ht Y.f Γ hΓ L hL
  obtain ⟨B₀'⟩ := baseReduction hp hr Y'.words Y'.realizes h₀ ht Y'.f Γ hΓ L hL
  exact (U.volume_eq_div hp hr h₀ hv B₀).trans (U'.volume_eq_div hp hr h₀ hv B₀').symm

end Inherited.At
end Langlands.Endoscopy.Weighted.Facet
