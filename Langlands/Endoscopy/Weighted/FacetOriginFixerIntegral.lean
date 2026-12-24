import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.BruhatTits.RationalPoints.AdjointEntryBoundedness
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.Geometry.Building.RootPointLieFieldExtension

/-! # Integrality of the full fixer after a torus shift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Helpers

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- Viewing a geometric point coming from a rational point as a section gives
exactly the usual extension of the rational point. -/
theorem sectionsEquiv_geometricPoint (G : GroupScheme (Spec (CommRingCat.of F)))
    (g : rationalPoints G) :
    sectionsEquiv G (geometricPoint G g) = rationalExtend F K G g := by
  unfold sectionsEquiv
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq]
  exact (affineBaseChangeEquiv_rationalExtend (k := F) («K» := K) (G := G) g).symm

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ}

attribute [local instance] affineBaseChange

/-- The torus shift carries the split bounds at `v` onto the bounds of the
same depth at the origin. -/
theorem Chart.Shift.splitBound_iff {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 d (adjoint C.G K (C.point h) X) ↔ C.splitBound v d X := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  simp only [C.adjoint_point_expand, Chart.splitBound, LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  obtain ⟨hr, he⟩ := hh a
  have hd : rootDepth (0 : ToralPoint D ℚ) d a = rootDepth v d a + v (D.datum.root a) := by
    simp [rootDepth]
  rw [he, AddValuation.map_mul, B.addValuation_power,
    add_comm _ (LocalField.algebraicExtensionAddValuation F K (z a)),
    hd, Rat.cast_add, WithTop.coe_add]
  exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

section Characters

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- Every geometric character evaluated on a point of the full fixer is
integral, since the norms of all powers are bounded on a compact subgroup. -/
theorem Chart.fixer_character_integral {g : rationalPoints C.G} (hg : g ∈ C.fixer v)
    (χ : rationalCharacters (extG C.G)) :
    (rationalCharacterEval χ (rationalExtend F K C.G g) : K) ∈ sepClosureIntegers F := by
  let _ := rationalPointTopology F C.G.X
  let _ := rationalPointTopology K (extG C.G).X
  have : IsAffine (extG C.G).X.left := by
    change IsAffine (Limits.pullback C.G.X.hom (algebraBaseMap F K))
    infer_instance
  let f := (rationalCharacterEval χ).comp (rationalExtend F K C.G)
  have hf : Continuous f := (continuous_rationalCharacterEval _ χ).comp
    (continuous_rationalExtend F K C.G (algebraMap_isometry F K).continuous)
  have hc := FixerTopology.isCompact_fixer BruhatTits.RationalPoints.adjointEntryBoundedness C v
  obtain ⟨b, hb⟩ := hc.bddAbove_image (Units.continuous_val.comp hf).norm.continuousOn
  rw [mem_sepClosureIntegers_iff_addValuation, ← WithTop.coe_zero, FixerTopology.le_ord_iff,
    zero_mul, neg_zero, Real.exp_zero]
  change ‖(f g : K)‖ ≤ 1
  by_contra! hgt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b hgt
  have hle : ‖(f (g ^ n) : K)‖ ≤ b := hb ⟨g ^ n, (C.fixer v).pow_mem hg n, rfl⟩
  rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hle
  exact hn.not_ge hle

end Characters

end Helpers

/-- Conjugation by the shifting point makes the full fixer integral for the
model at the origin. -/
theorem originFixerIntegral : OriginFixerIntegralStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C S M v h hh g hg
  change sectionsEquiv C.G (C.point h * geometricPoint C.G g * (C.point h)⁻¹) ∈
    M.model.integralPoints
  rw [M.mem_integralPoints, MulEquiv.symm_apply_apply]
  constructor
  · intro χ
    simp only [map_mul, map_inv, sectionsEquiv_geometricPoint]
    rw [mul_comm _ (rationalCharacterEval χ (rationalExtend F (SeparableClosure F) C.G g)),
      mul_inv_cancel_right]
    exact Chart.fixer_character_integral hg χ
  · intro X
    have hf : ∀ Y, C.splitBound v 0 (adjoint C.G (SeparableClosure F) (geometricPoint C.G g) Y) ↔
        C.splitBound v 0 Y := ((C.fixes_iff v g).mp hg).2 0
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hh.splitBound_iff, hf, ← hh.splitBound_iff 0 (adjoint C.G (SeparableClosure F) (C.point h)⁻¹ X),
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end Langlands.Endoscopy.Weighted.Facet
