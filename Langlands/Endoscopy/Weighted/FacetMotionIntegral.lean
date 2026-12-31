import Langlands.Endoscopy.Weighted.FacetMotionKernelImage
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Characters and Lie lattices under a restriction of origin models -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

namespace MotionIntegral

section Coordinates

variable {G H : GroupScheme (Spec (CommRingCat.of (SeparableClosure F)))}

/-- A regular function on the model's generic fibre that agrees with the
powers of a scalar on the powers of an integral point detects integrality
of the scalar. -/
theorem integral_of_eval_powers [IsAffine G.X.left] (M : IntegralModel O K G)
    {g : rationalPoints G} (hg : g ∈ M.integralPoints) (a : Γ(G.X.left, ⊤))
    {z : K} (he : ∀ n : ℕ, z ^ n =
      G.affinePointEvaluation (CommAlgCat.of K K) (rationalCoeffEquiv K G (g ^ n)) a) :
    z ∈ O := by
  obtain ⟨b, hb⟩ := M.exists_valuation_bound (v := sepClosureValuation F)
    (fun r => r.property) a
  change sepClosureValuation F z ≤ 1
  by_contra! hz
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b hz
  apply hn.not_ge
  rw [← map_pow, he]
  exact hb _ (M.integralPoints.pow_mem hg n)

/-- Pull back an ambient character as a regular function. -/
theorem integral_map [IsAffine G.X.left] (M : IntegralModel O K G) (j : G ⟶ H)
    {g : rationalPoints G} (hg : g ∈ M.integralPoints) (χ : rationalCharacters H) :
    (rationalCharacterEval χ (rationalPoints.map j g) : K) ∈ O := by
  apply integral_of_eval_powers M hg (j.hom.hom.left.appTop
    (IntegralModel.rationalCharacterCoordinate χ))
  intro n
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow,
    IntegralModel.rationalCharacterEval_val_eq_evaluation, rationalCoeffEquiv_map,
    affinePointsTarget_apply, affinePointEvaluation_postcomp]

/-- A subgroup character need only extend as a regular function on the
ambient group. Closedness of the inclusion suffices. -/
theorem integral_of_map [IsAffine H.X.left] (M : IntegralModel O K H)
    {j : G ⟶ H} (hj : IsClosedSubgroup j) {g : rationalPoints G}
    (hg : rationalPoints.map j g ∈ M.integralPoints) (χ : rationalCharacters G) :
    (rationalCharacterEval χ g : K) ∈ O := by
  let : IsClosedImmersion j.hom.hom.left := hj
  obtain ⟨a, ha⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine j.hom.hom.left).2
    (IntegralModel.rationalCharacterCoordinate χ)
  apply integral_of_eval_powers M hg a
  intro n
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow,
    IntegralModel.rationalCharacterEval_val_eq_evaluation, rationalCoeffEquiv_map,
    affinePointsTarget_apply, affinePointEvaluation_postcomp, ha]

end Coordinates

section Sections

variable (L : Type u) [Field L] [Algebra F L]
local notation "extL" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F L)) G

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_sections_aux {G H : GroupScheme (Spec (CommRingCat.of F))} (j : G ⟶ H)
    (x : GeometricLie.Points L G) :
    rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F L)).map j)
      (((Lie.affineBaseChangeEquiv F L G L).symm.trans
        (AffineWeil.sectionsCoeffEquiv L (extL G)).symm) x) =
      ((Lie.affineBaseChangeEquiv F L H L).symm.trans
        (AffineWeil.sectionsCoeffEquiv L (extL H)).symm) (x ≫ j.hom.hom) := by
  apply (AffineWeil.sectionsCoeffEquiv L (extL H)).injective
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    AffineWeil.sectionsCoeffEquiv_target, MulEquiv.apply_symm_apply]
  apply (Lie.affineBaseChangeEquiv F L H L).injective
  rw [MulEquiv.apply_symm_apply, affineBaseChangeEquiv_comp_baseChange, MulEquiv.apply_symm_apply]

end Sections

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Postcomposition of geometric points in section coordinates. -/
theorem map_sections {G H : GroupScheme (Spec (CommRingCat.of F))} (j : G ⟶ H)
    (x : GeometricLie.Points K G) :
    rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map j)
      (sectionsEquiv G x) = sectionsEquiv H (x ≫ j.hom.hom) :=
  map_sections_aux K j x

end MotionIntegral

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k} {S₀ : SplitChart R₀ k}
    {h : R ⊆ R₀} {j : C.G ⟶ C₀.G}

namespace Chart.OriginModel

variable (M : C.OriginModel S) (M₀ : C₀.OriginModel S₀)

/-- Integrality of the image implies integrality in the subgroup. -/
theorem integral_of_image (hj : C₀.Restricts C h j) {x : GeometricLie.Points K C.G}
    (hx : sectionsEquiv C₀.G (x ≫ j.hom.hom) ∈ M₀.model.integralPoints) :
    sectionsEquiv C.G x ∈ M.model.integralPoints := by
  apply (M.mem_integralPoints _).mpr
  rw [MulEquiv.symm_apply_apply]
  constructor
  · let : IsAffine (extG C₀.G).X.left := by
      change IsAffine (Limits.pullback C₀.G.X.hom (algebraBaseMap F K))
      infer_instance
    rw [← MotionIntegral.map_sections] at hx
    exact MotionIntegral.integral_of_map M₀.model
      (hj.closed.baseChange (algebraBaseMap F K)) hx
  · have he := ((M₀.mem_integralPoints _).mp hx).2
    rw [MulEquiv.symm_apply_apply] at he
    intro X
    rw [← hj.splitBound_map_iff, ← hj.splitBound_map_iff, SplitExistence.targetMapLinear_adjoint]
    exact he _

/-- Integrality in the ambient group for a section of the subgroup reduces
to preservation of the ambient Lie lattice. -/
theorem image_integral_iff (j : C.G ⟶ C₀.G) {x : GeometricLie.Points K C.G}
    (hx : sectionsEquiv C.G x ∈ M.model.integralPoints) :
    sectionsEquiv C₀.G (x ≫ j.hom.hom) ∈ M₀.model.integralPoints ↔
      ∀ X, C₀.splitBound 0 0 (GroupScheme.adjoint C₀.G K (x ≫ j.hom.hom) X) ↔ C₀.splitBound 0 0 X := by
  rw [M₀.mem_integralPoints, MulEquiv.symm_apply_apply]
  apply and_iff_right
  let : IsAffine (extG C.G).X.left := by
    change IsAffine (Limits.pullback C.G.X.hom (algebraBaseMap F K))
    infer_instance
  rw [← MotionIntegral.map_sections]
  exact MotionIntegral.integral_map M.model _ hx

end Chart.OriginModel

/-- The ambient Lie lattice is preserved by the subgroup's integral points. -/
def OriginLieRestrictionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {h : R ⊆ R₀} {C : Chart R P} {C₀ : Chart R₀ P} {j : C.G ⟶ C₀.G}
    {S : SplitChart R k}, C₀.NormalizedBy W → C₀.Restricts C h j →
  ∀ (M : C.OriginModel S) (x : GeometricLie.Points (SeparableClosure F) C.G),
    sectionsEquiv C.G x ∈ M.model.integralPoints →
    ∀ X, C₀.splitBound 0 0 (GroupScheme.adjoint C₀.G (SeparableClosure F) (x ≫ j.hom.hom) X) ↔
      C₀.splitBound 0 0 X

theorem originIntegralRestriction_of_lie (hl : OriginLieRestrictionStatement.{i,x,y,r,u}) :
    OriginIntegralRestrictionStatement.{i,x,y,r,u} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ A B P W h C C₀ j S S₀ hn hj M M₀ x
  exact ⟨fun hx => (M.image_integral_iff M₀ j hx).mpr (hl hp hr hn hj M x hx),
    M.integral_of_image M₀ hj⟩

end Langlands.Endoscopy.Weighted.Facet
