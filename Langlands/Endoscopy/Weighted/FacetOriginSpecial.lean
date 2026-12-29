import Langlands.Endoscopy.Weighted.FacetOriginGeneric
import Langlands.Endoscopy.Weighted.FacetChevalleyFieldComparison
import Langlands.FieldTheory.ClosureTransport

/-! # Residue comparison in the matrix coordinates of the two pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing SplitExistence
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}


local notation "O" => sepClosureIntegers F
local notation "κ" => ResidueField O
local notation "Ω" => AlgebraicClosure k

open ChevalleyIntegral Matrix
attribute [local instance] originAffineExtension

namespace OriginMatrices

variable {C : Chart R P} {S : SplitChart R k} (T : OriginMatrices C S)
variable (M : T.Realization)

private local instance : IsAffineHom T.special.H.X.hom := T.special.affine
private local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom

/-- On geometric residue points use the second pinned model after undoing base change. -/
def residueMatrix (g : GeometricLie.Points Ω S.G) : GeneralLinearGroup (Fin T.n) Ω :=
  modelMatrix (p := C.residuePin S) T.special ((Lie.affineBaseChangeEquiv k Ω S.G Ω).symm g)

theorem residueMatrix_injective : Function.Injective T.residueMatrix := by
  intro g g' h
  let e := ((C.residuePin S).chevalleyIso T.special).groupIso
  have : Mono T.special.i.hom.hom := T.special.mono_i
  apply (Lie.affineBaseChangeEquiv k Ω S.G Ω).symm.injective
  apply (Lie.postIso e Ω).symm.injective
  apply (cancel_mono T.special.i.hom.hom).mp
  apply (GeneralLinear.affinePointsEquiv (Fin T.n) (CommRingCat.of Ω)
    (CommAlgCat.of Ω Ω)).injective
  unfold residueMatrix modelMatrix at h
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc] at h
  exact h

/-- Comparison with the split chart, specified by its matrices on points and tangents. -/
structure ResidueComparison where
  points : Lie.AffinePoints M.N κ ≃* GeometricLie.Points Ω S.G
  tangent : Additive (lieKernel M.N κ) ≃+ Additive (lieKernel S.G Ω)
  points_matrix (g) : T.residueMatrix (points g) =
    GeneralLinearGroup.map B.extensionIntegersResidue.toRingHom
      (M.rep.affineMatrix (CommAlgCat.of O κ) g)
  tangent_matrix (v) : T.Z (tangent v) = (M.rep.kernelDifferential κ v).map B.extensionIntegersResidue

private theorem Z_post (z : Additive (lieKernel T.special.H Ω)) :
    T.Z (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω
      (Lie.targetEquiv ((C.residuePin S).chevalleyIso T.special).groupIso Ω z)) =
        T.special.lieMat Ω z := by
  rw [Z_apply, LinearEquiv.symm_apply_apply]
  let e := Lie.targetEquiv ((C.residuePin S).chevalleyIso T.special).groupIso Ω
  change T.special.lieMat Ω (e.symm (e z)) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 3200000 in
theorem nonempty_residueComparison
    (hfield : LeviCoordinates.ChevalleyFieldComparisonStatement.{u,r,i,x,y}) :
    Nonempty (T.ResidueComparison M) := by
  have : IsAlgClosed κ :=
    Langlands.FieldTheory.isAlgClosed_of_ringEquiv _ B.extensionIntegersResidue.symm
  let : Module.Finite ℤ (characterLattice C.originPin.torus) := Module.Finite.equiv C.L.weight
  obtain ⟨H⟩ := T.common.left.nonempty_chevGroup κ
  obtain ⟨⟨p, hp⟩, ⟨t, ht⟩⟩ :=
    hfield T.common (E := κ) (E' := Ω) B.extensionIntegersResidue H T.special
  let e := ((C.residuePin S).chevalleyIso T.special).groupIso
  let a := Lie.affineBaseChangeEquiv k Ω S.G Ω
  let b := Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω
  refine ⟨⟨(M.points κ H).symm.trans (p.trans ((Lie.postIso e Ω).trans a)),
    (M.tangents κ H).symm.toAddEquiv.trans (t.trans
      (((Lie.targetEquiv e Ω).trans b).toAddEquiv)), ?_, ?_⟩⟩
  · intro g
    obtain ⟨x, rfl⟩ := (M.points κ H).surjective g
    rw [M.points_matrix, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      MulEquiv.trans_apply, MulEquiv.trans_apply]
    refine Eq.trans ?_ (hp x)
    unfold residueMatrix modelMatrix
    rw [show Lie.affineBaseChangeEquiv k Ω S.G Ω = a from rfl, MulEquiv.symm_apply_apply,
      Grp.comp_hom_hom, ← Category.assoc]
    change GeneralLinear.affinePointsEquiv _ _ _
      (((Lie.postIso e Ω).symm (Lie.postIso e Ω (p x))) ≫ T.special.i.hom.hom) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  · intro v
    let x := (M.tangents κ H).symm v
    have hx : M.rep.kernelDifferential κ v = H.lieMat κ x := by
      exact ((congrArg (M.rep.kernelDifferential κ)
        ((M.tangents κ H).apply_symm_apply v)).symm.trans (M.tangents_matrix κ H x))
    rw [hx]
    exact (T.Z_post (t x)).trans (ht x)

namespace ResidueComparison

variable {T M} (U : T.ResidueComparison M)

theorem scalar (c : κ) (X : Additive (lieKernel M.N κ)) :
    U.tangent (c • X) = B.extensionIntegersResidue c • U.tangent X := by
  apply T.Z_injective
  rw [U.tangent_matrix, map_smul, map_smul, U.tangent_matrix]
  ext a b
  exact map_mul B.extensionIntegersResidue _ _

private theorem matrix_adjoint (g : GeometricLie.Points Ω S.G) (X : Additive (lieKernel S.G Ω)) :
    T.Z (adjoint S.G Ω g X) =
      (T.residueMatrix g).val * T.Z X * (T.residueMatrix g)⁻¹.val := by
  obtain ⟨g, rfl⟩ := (Lie.affineBaseChangeEquiv k Ω S.G Ω).surjective g
  obtain ⟨X, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).surjective X
  rw [← Lie.kernelBaseChangeLinearEquiv_adjoint, Z_apply, Z_apply, residueMatrix,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    pinnedLieMatrix_adjoint]

private theorem map_conjugate {E E' : Type*} [Field E] [Field E'] {n : ℕ} (e : E ≃+* E')
    (g : GeneralLinearGroup (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    (g.val * X * g⁻¹.val).map e = (GeneralLinearGroup.map e.toRingHom g).val *
      X.map e * (GeneralLinearGroup.map e.toRingHom g)⁻¹.val := by
  rw [← GeneralLinearGroup.map_inv, Matrix.map_mul, Matrix.map_mul]
  rfl

theorem equivariant (g : Lie.AffinePoints M.N κ) (X : Additive (lieKernel M.N κ)) :
    U.tangent (adjoint M.N κ g X) = adjoint S.G Ω (U.points g) (U.tangent X) := by
  have h : M.rep.kernelDifferential κ (adjoint M.N κ g X) =
      (M.rep.affineMatrix (CommAlgCat.of O κ) g).val * M.rep.kernelDifferential κ X *
        (M.rep.affineMatrix (CommAlgCat.of O κ) g)⁻¹.val :=
    M.rep.tangentMatrix_conjugation κ g X.toMul
  apply T.Z_injective
  rw [U.tangent_matrix, h, matrix_adjoint, U.points_matrix, U.tangent_matrix]
  exact map_conjugate B.extensionIntegersResidue _ _

end ResidueComparison
end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
