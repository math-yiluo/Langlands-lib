import Langlands.Endoscopy.Weighted.ToralRealization
import Langlands.Endoscopy.Weighted.ScalarToralChart
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Descent of toral vectors over varying extensions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

namespace toralCoordinate

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {D : BasedDatum}
local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

/-- Lie algebra inclusion applied to the geometric vector with given
toral values. The linear map is independent of the upper field. -/
def chartVector (i : T.toGrp ⟶ M)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T).toGrp)
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) :
    ToralPoint D Ω →ₗ[Ω] Additive (lieKernel M Ω) :=
  (Lie.targetMapLinear i Ω).comp (lift hs e)

variable (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

/-- Express upper character values in the original separable closure. -/
def pullValues (Y : ToralPoint D L) : ToralPoint D Ω :=
  j.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp Y

omit [Algebra F E] [IsScalarTower F E (SeparableClosure E)] in
theorem pullValues_apply (Y : ToralPoint D L) (χ : D.X) :
    j (pullValues j Y χ) = Y χ := j.apply_symm_apply _

variable (i : T.toGrp ⟶ M)
    (hs : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T).toGrp)
    (e : D.X ≃ₗ[ℤ] geometricCharacters T)
    (Y : ToralPoint D (SeparableClosure E))

theorem chartVector_fixed
    (τ : Gal(L/E)) (hY : ∀ χ, Y (latticeAction e (scalarRestriction j τ) χ) = τ (Y χ)) :
    lieKernelMapLinear M (τ.restrictScalars F).toAlgHom
      (lieKernelMapLinear M j.toAlgHom (chartVector i hs e (pullValues j Y))) =
      lieKernelMapLinear M j.toAlgHom (chartVector i hs e (pullValues j Y)) := by
  have hv : ∀ χ, pullValues j Y (latticeAction e (scalarRestriction j τ) χ) =
      scalarRestriction j τ (pullValues j Y χ) := by
    intro χ
    apply j.injective
    rw [pullValues_apply, scalarRestriction_apply, pullValues_apply, hY]
  have hc : (τ.restrictScalars F).toAlgHom.comp j.toAlgHom =
      j.toAlgHom.comp (scalarRestriction j τ).toAlgHom :=
    AlgHom.ext fun a => (scalarRestriction_apply j τ a).symm
  apply Additive.toMul.injective
  let t := (lift hs e (pullValues j Y)).toMul
  change lieKernelMap M (τ.restrictScalars F).toAlgHom
    (lieKernelMap M j.toAlgHom (Lie.targetMap i Ω t)) =
    lieKernelMap M j.toAlgHom (Lie.targetMap i Ω t)
  have ht : lieKernelMap T.toGrp (scalarRestriction j τ).toAlgHom t = t :=
    lift_fixed hs e _ _ hv
  rw [← lieKernelMap_comp, hc, lieKernelMap_comp, lieKernelMap_target, ht]

variable [LocallyOfFiniteType M.X.hom]

/-- Effective descent of the coefficients of a group defined over the
lower field, with respect to the upper Galois group. -/
theorem descend_fixed (z : Additive (lieKernel M L))
    (hz : ∀ τ : Gal(L/E), lieKernelMapLinear M (τ.restrictScalars F).toAlgHom z = z) :
    ∃ y : Additive (lieKernel M E),
      lieKernelMapLinear M (IsScalarTower.toAlgHom F E L) y = z := by
  let c := Lie.finiteCoordinates M
  have hc (a) : c.equiv (CommAlgCat.of F L) z a ∈ Set.range (algebraMap E L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hn :
        c.equiv (CommAlgCat.of F L) (lieKernelMapLinear M (τ.restrictScalars F).toAlgHom z) =
          fun a => τ (c.equiv (CommAlgCat.of F L) z a) :=
      c.naturality (CommAlgCat.ofHom (τ.restrictScalars F).toAlgHom) z
    rw [hz τ] at hn
    exact congrFun hn.symm a
  let f : Fin (Module.finrank F (Additive (lieKernel M F))) → E := fun a => (hc a).choose
  refine ⟨(c.equiv (CommAlgCat.of F E)).symm f, ?_⟩
  apply (c.equiv (CommAlgCat.of F L)).injective
  have hn :
      c.equiv (CommAlgCat.of F L) (lieKernelMapLinear M (IsScalarTower.toAlgHom F E L)
          ((c.equiv (CommAlgCat.of F E)).symm f)) =
        fun a => algebraMap E L (c.equiv (CommAlgCat.of F E)
          ((c.equiv (CommAlgCat.of F E)).symm f) a) :=
    c.naturality (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E L)) _
  refine hn.trans ?_
  rw [LinearEquiv.apply_symm_apply]
  funext a
  exact (hc a).choose_spec

/-- The original chart produces an upper rational vector whenever the
specified upper values are equivariant for its restricted action. -/
theorem descend (hY : ∀ τ : Gal(L/E), ∀ χ,
    Y (latticeAction e (scalarRestriction j τ) χ) = τ (Y χ)) :
    ∃ y : Additive (lieKernel M E),
      lieKernelMapLinear M (IsScalarTower.toAlgHom F E L) y =
        lieKernelMapLinear M j.toAlgHom (chartVector i hs e (pullValues j Y)) :=
  descend_fixed _ fun τ => chartVector_fixed j i hs e Y τ (hY τ)

end toralCoordinate
end Langlands.Endoscopy.Weighted
