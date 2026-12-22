import Langlands.Endoscopy.Weighted.ToralNearby
import Langlands.Endoscopy.Weighted.ScalarGeometricMatch

/-! # Transport of a common geometric diagonalizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard toralCoordinate PrimeDescent
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of E))}

local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M
variable (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ≅ N)
    (j : K →ₐ[F] L)

/-- The upper point induced by the coefficient map and the group isomorphism. -/
def stagePoint (m : Points K M) : Points L N :=
  (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j m) ≫ i.hom.hom.hom

variable [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
private local instance : IsAffineHom (ME).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

/-- Read a vector with coefficients in the extension field in the Lie
algebra of the upper group. -/
def stageLie : Additive (lieKernel M E) →ₗ[E] RationalLie.Space N :=
  (Lie.targetMapLinear i.hom E).comp (Lie.kernelBaseChangeLinearEquiv F E M E).symm.toLinearMap

theorem stageLie_base (x : RationalLie.Space M) :
    stageLie i (lieKernelMapLinear M (Algebra.ofId F E) x) = scalarLie i x := rfl

theorem stagePoint_adjoint (g : Points K M) (x : Additive (lieKernel M K)) :
    adjoint N L (stagePoint i j g)
      (Additive.ofMul (scalarTangent i.hom j x.toMul)) =
      Additive.ofMul (scalarTangent i.hom j (adjoint M K g x).toMul) := by
  let B := Lie.kernelBaseChangeLinearEquiv F E M L
  unfold stagePoint
  change adjoint N L _
    (Lie.targetMapLinear i.hom L (B.symm (lieKernelMapLinear M j x))) =
    Lie.targetMapLinear i.hom L (B.symm (lieKernelMapLinear M j (adjoint M K g x)))
  rw [← lieKernelHomLinear_adjoint, adjoint_naturality]
  apply congrArg (Lie.targetMapLinear i.hom L)
  apply B.injective
  unfold B
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem stageLie_extend {y : Additive (lieKernel M E)} {z : Additive (lieKernel M K)}
    (hy : lieKernelMapLinear M (IsScalarTower.toAlgHom F E L) y = lieKernelMapLinear M j z) :
    (extend L N (stageLie i y)).val = Additive.ofMul (scalarTangent i.hom j z.toMul) := by
  let B := Lie.kernelBaseChangeLinearEquiv F E M E
  let D := Lie.kernelBaseChangeLinearEquiv F E M L
  change lieKernelMapLinear N (Algebra.ofId E L) (Lie.targetMapLinear i.hom E (B.symm y)) =
    Lie.targetMapLinear i.hom L (D.symm (lieKernelMapLinear M j z))
  rw [lieKernelMapLinear_targetMapLinear]
  apply congrArg (Lie.targetMapLinear i.hom L)
  apply D.injective
  unfold D B
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply]
  exact hy

end GeometricLie

namespace TorusAlignment
variable {F E : Type u} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient E Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}
    [Algebra F E] [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    {H : LeviExtension C.i C'.i} (A : TorusAlignment C C' H)
    (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)
local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

theorem scalar_diagonal (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (hY : ∀ χ, j (X χ) = Y χ) :
    scalarTangent H.levi.hom j.toAlgHom (C.diagonalVector X).toMul = (C'.diagonalVector Y).toMul := by
  let t := (lift C.P.isSplitTorus C.L.weight X).toMul
  let t' := (lift C'.P.isSplitTorus C'.L.weight Y).toMul
  change scalarTangent H.levi.hom j.toAlgHom (Lie.targetMap C.P.inclusion Ω t) =
    Lie.targetMap C'.P.inclusion L t'
  rw [scalarTangent.target j.toAlgHom H.levi.hom (CommGroupScheme.groupHom A.torus.hom)
    C.P.inclusion C'.P.inclusion A.inclusion]
  apply congrArg (Lie.targetMap C'.P.inclusion L)
  apply toralCoordinate.ext E L C'.P.torus C'.P.isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := C'.L.weight.surjective ψ
  refine Eq.trans ?_ (lift_apply C'.P.isSplitTorus C'.L.weight Y χ).symm
  rw [A.weight]
  exact (toralCoordinate.scalar _ _ A.torus j.toAlgHom A.sep hj A.tower (C.L.weight χ) t).trans
    ((congrArg j (lift_apply C.P.isSplitTorus C.L.weight X χ)).trans (hY χ))

theorem diagonalizes_stage (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    {y : Additive (lieKernel C.M E)} {z : Additive (lieKernel C.M Ω)} {m : Points Ω C.M}
    (hy : lieKernelMapLinear C.M (IsScalarTower.toAlgHom F E L) y =
      lieKernelMapLinear C.M j.toAlgHom z)
    (hz : adjoint C.M Ω m z = C.diagonalVector X) (hY : ∀ χ, j (X χ) = Y χ) :
    C'.Diagonalizes (stageLie H.levi y) Y (stagePoint H.levi j.toAlgHom m) := by
  apply LocalLevi.diagonalizes_iff.mpr
  rw [stageLie_extend H.levi j.toAlgHom hy, stagePoint_adjoint, hz, A.scalar_diagonal j hj hY]
  rfl

theorem diagonalizes_base (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    {x : RationalLie.Space C.M} {m : Points Ω C.M} (hm : C.Diagonalizes x X m)
    (hY : ∀ χ, j (X χ) = Y χ) :
    C'.Diagonalizes (scalarLie H.levi x) Y (stagePoint H.levi j.toAlgHom m) := by
  rw [← stageLie_base]
  exact A.diagonalizes_stage j hj ((Lie.lieKernelMapLinear_base C.M (IsScalarTower.toAlgHom F E L) x).trans
    (Lie.lieKernelMapLinear_base C.M j.toAlgHom x).symm) (LocalLevi.diagonalizes_iff.mp hm) hY

end TorusAlignment

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    {C' : LocalLevi π' ρ S} {H : LeviExtension C.i C'.i}

theorem RealizesDiagonal.diagonalizes {m : Points (SeparableClosure F) C.M}
    {Y : ToralPoint D (SeparableClosure P.K)} {y : Additive (lieKernel C.M P.K)}
    (hy : C.RealizesDiagonal P m Y y) (A : TorusAlignment C C' H)
    (hj : A.sep = Spec.map (CommRingCat.ofHom P.closureEquiv.toRingEquiv.toRingHom)) :
    C'.Diagonalizes (stageLie H.levi y) Y (stagePoint H.levi P.closureEquiv.toAlgHom m) := by
  obtain ⟨z, hz, hm⟩ := hy
  exact A.diagonalizes_stage P.closureEquiv hj hz hm (pullValues_apply P.closureEquiv Y)

end LocalLevi
end Langlands.Endoscopy.Weighted
