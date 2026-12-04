import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.IntegralModel.LieLattice
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Torus.GaloisNormUnit
import Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange

/-! # Lie lattices under affine Weil restriction

For a finite projective `R`-algebra `S` and an affine group `H` of finite type over `S`,
the dual-number identity kernel of the Weil restriction `R_{S/R}(H)` over `R` is identified
with the dual-number identity kernel of `H` over `S`. Under this identification the
differential of the Weil unit `G → R_{S/R}(G_S)` is extension of tangent coefficients, and
for the restricted integral model `AffineWeilGeneric.model` a generic tangent vector lies in
the Lie lattice exactly when its image lies in the Lie lattice of the original model. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.AffineWeil

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private theorem tensorTo_fst :
    (TrivSqZeroExt.fstHom S S S).comp (DualNumberBaseChange.tensorTo R S) =
      (Algebra.TensorProduct.rid R S S).toAlgHom.comp
        (Algebra.TensorProduct.lTensor (S := S) S (TrivSqZeroExt.fstHom R R R)) := by
  rw [DualNumberBaseChange.augmentation_comp_tensorTo]
  apply Algebra.TensorProduct.ext'
  intro s z
  rw [AlgHom.comp_apply]
  simp [DualNumberBaseChange.tensorAugmentation, Algebra.TensorProduct.rid_tmul,
    Algebra.smul_def, mul_comm]

variable [Module.Finite R S] [Module.Projective R S]
  (H : GroupScheme (Spec (CommRingCat.of S)))
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local notation "W" => groupScheme R S H

/-- The point equivalence for Weil restriction evaluated on actual dual numbers. -/
def dualNumberPointsEquiv : Lie.AffinePoints W (DualNumber R) ≃*
    Lie.AffinePoints H (DualNumber S) :=
  (pointsEquiv R S H (DualNumber R)).trans
    (H.affinePointFunctor.mapIso
      (CommAlgCat.isoMk (DualNumberBaseChange.tensorEquiv R S))).groupIsoToMulEquiv

@[simp] theorem dualNumberPointsEquiv_apply (p : Lie.AffinePoints W (DualNumber R)) :
    dualNumberPointsEquiv R S H p =
      Lie.affineMap H (DualNumberBaseChange.tensorTo R S)
        (pointsEquiv R S H (DualNumber R) p) := rfl

theorem reduction_dualNumberPointsEquiv (p : Lie.AffinePoints W (DualNumber R)) :
    Lie.reduction H (dualNumberPointsEquiv R S H p) =
      basePointsEquiv R S H (Lie.reduction W p) := by
  rw [dualNumberPointsEquiv_apply, Lie.reduction, ← Lie.affineMap_comp, tensorTo_fst,
    Lie.affineMap_comp]
  change Lie.affineMap H (Algebra.TensorProduct.rid R S S).toAlgHom
    (H.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.lTensor (S := S) S (TrivSqZeroExt.fstHom R R R)))
      (pointsEquiv R S H (DualNumber R) p)) = _
  rw [← pointsEquiv_naturality]
  rfl

/-- The dual-number identity kernel of a Weil restriction is the identity
kernel of the original group over the coefficient ring. -/
def dualNumberKernelEquiv : lieKernel W R ≃* lieKernel H S := by
  let e := dualNumberPointsEquiv R S H
  have he (p : Lie.AffinePoints W (DualNumber R)) :
      Lie.reduction H (e p) = 1 ↔ Lie.reduction W p = 1 := by
    rw [reduction_dualNumberPointsEquiv, ← (basePointsEquiv R S H).map_one,
      (basePointsEquiv R S H).injective.eq_iff]
  exact
    { toFun := fun p => ⟨e p.val, (he p.val).mpr p.property⟩
      invFun := fun q => ⟨e.symm q.val, (he _).mp (by rw [e.apply_symm_apply]; exact q.property)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.val)
      map_mul' := fun p q => Subtype.ext (e.map_mul p.val q.val) }

@[simp] theorem dualNumberKernelEquiv_val (x : lieKernel W R) :
    (dualNumberKernelEquiv R S H x).val = dualNumberPointsEquiv R S H x.val := rfl

section Unit

variable (G : GroupScheme (Spec (CommRingCat.of R)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1300000 in
/-- The differential of the Weil unit is extension of tangent coefficients. -/
theorem dualNumberKernelEquiv_target_unit (x : lieKernel G R) :
    dualNumberKernelEquiv R S (unitBaseChange R S G)
        (Lie.targetMap (unit R S G) R x) = Lie.kernelFieldExtension (k := R) (K := S) G x := by
  apply Subtype.ext
  rw [dualNumberKernelEquiv_val, dualNumberPointsEquiv_apply]
  change Lie.affineMap (unitBaseChange R S G) (DualNumberBaseChange.tensorTo R S)
    (pointsEquiv R S (unitBaseChange R S G) (CommAlgCat.of R (DualNumber R))
      (G.affinePointsTarget (unit R S G) (CommAlgCat.of R (DualNumber R)) x.val)) = _
  rw [unit_affinePoints]
  change (unitBaseChange R S G).affinePointMap
    (CommAlgCat.ofHom (DualNumberBaseChange.tensorTo R S))
    (affinePointsBaseChangeMulEquiv R S (S ⊗[R] DualNumber R) G
      (G.affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : DualNumber R →ₐ[R] S ⊗[R] DualNumber R))
        x.val)) = _
  rw [affinePointsBaseChangeMulEquiv_naturality]
  have hcoeff : ((DualNumberBaseChange.tensorTo R S).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : DualNumber R →ₐ[R] S ⊗[R] DualNumber R) =
        GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R S) := by
    apply AlgHom.ext
    intro d
    change DualNumberBaseChange.tensorTo R S (1 ⊗ₜ[R] d) = _
    rw [DualNumberBaseChange.tensorTo_tmul, TrivSqZeroExt.inl_one, one_mul]
    rfl
  have hmap :
      G.affinePointMap (CommAlgCat.ofHom
        ((DualNumberBaseChange.tensorTo R S).restrictScalars R))
        (G.affinePointMap (CommAlgCat.ofHom (X := DualNumber R) (Y := S ⊗[R] DualNumber R)
          Algebra.TensorProduct.includeRight) x.val) =
        (lieKernelMap G (Algebra.ofId R S) x).val := by
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, hcoeff]
    rfl
  rw [hmap]
  apply (Lie.affineBaseChangeEquiv R S G (DualNumber S)).injective
  rw [affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv]
  exact (congrArg (fun z : lieKernel G S => z.val)
    ((Lie.kernelBaseChangeEquiv R S G S).apply_symm_apply
      (lieKernelMap G (Algebra.ofId R S) x))).symm

end Unit

end Langlands.GroupScheme.AffineWeil

namespace Langlands.GroupScheme.IntegralModel.AffineWeilGeneric

variable (A F O K : Type u)
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O]

local notation "D" R:max => DualNumber R
local notation "dmap" X:max Y:max => GeneralLinear.DualNumber.coefficientAlgMap
  (R := CommRingCat.of X) (Algebra.ofId X Y)

attribute [local instance] testBaseAlgebra testScalarTower

/-- The dual numbers over `F` as an `F`-algebra object. The definition is kept
opaque to instance search, so that its `A`-algebra structure is the generic one. -/
private def dualF : CommAlgCat.{u} (CommRingCat.of F) := CommAlgCat.of F (D F)

private def dualTest : D A →ₐ[A] dualF F where
  toRingHom := (dmap A F).toRingHom
  commutes' a := (dmap A F).commutes a

omit [IsDomain A] [IsFractionRing A F] in
private theorem dualTest_apply (d : D A) : dualTest A F d = (dmap A F) d := rfl

omit [Module.Projective A O] in
private theorem coefficientEquiv_dualNumber :
    (((DualNumberBaseChange.tensorTo F K).restrictScalars O).comp
        (coefficientEquiv A F O K (dualF F)).toAlgHom).comp
        (Algebra.TensorProduct.lTensor (S := O) O (dualTest A F)) =
      (dmap O K).comp (DualNumberBaseChange.tensorTo A O) := by
  apply Algebra.TensorProduct.ext'
  intro o d
  change DualNumberBaseChange.tensorTo F K
      (coefficientEquiv A F O K (dualF F) (o ⊗ₜ[A] dualTest A F d)) =
    (dmap O K) (DualNumberBaseChange.tensorTo A O (o ⊗ₜ[A] d))
  rw [coefficientEquiv_tmul A F O K (dualF F) o (dualTest A F d)]
  erw [DualNumberBaseChange.tensorTo_tmul F K (algebraMap O K o) ((dmap A F) d)]
  rw [DualNumberBaseChange.tensorTo_tmul, map_mul]
  apply TrivSqZeroExt.ext <;>
    simp [GeneralLinear.DualNumber.coefficientAlgMap, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, ← IsScalarTower.algebraMap_apply A O K,
      ← IsScalarTower.algebraMap_apply A F K]

variable {G : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel O K G) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [Smooth M.group.X.hom]

local instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

local notation "W" => genericGroup A F O K G
local notation "P" => model A F O K M

set_option maxHeartbeats 1300000 in
/-- The Weil point comparison commutes with the maps from integral tangent
vectors to generic tangent vectors. -/
theorem dualNumberKernelEquiv_lieMap (X : (P).LieModule) :
    letI := genericFinite A F O K
    AffineWeil.dualNumberKernelEquiv F K G
        (GenericLie.equiv A W ((P).lieMap X)).toMul =
      (GenericLie.equiv O G
        (M.lieMap (Additive.ofMul
          (AffineWeil.dualNumberKernelEquiv A O M.group X.toMul)))).toMul := by
  let := genericFinite A F O K
  let Y := lieKernelMap (P).group (Algebra.ofId A F) X.toMul
  let y := ((Lie.kernelBaseChangeLinearEquiv A F (P).group F).symm (Additive.ofMul Y)).toMul
  have hy : Lie.affineBaseChangeEquiv A F (P).group (D F) y.val = Y.val :=
    congrArg (fun z : Additive (lieKernel (P).group F) => z.toMul.val)
      ((Lie.kernelBaseChangeLinearEquiv A F (P).group F).apply_symm_apply (Additive.ofMul Y))
  have hy' : (affinePointsBaseChangeMulEquiv A F (D F) (P).group).symm y.val = Y.val := by
    have h := affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv A F (D F) (P).group
      ((affinePointsBaseChangeMulEquiv A F (D F) (P).group).symm y.val)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm.trans hy
  apply Subtype.ext
  simp only [AffineWeil.dualNumberKernelEquiv_val, AffineWeil.dualNumberPointsEquiv_apply]
  change Lie.affineMap G (DualNumberBaseChange.tensorTo F K)
      (AffineWeil.pointsEquiv F K G (D F) (y.val ≫ (iso A F O K M).hom.hom.hom)) = _
  rw [iso_hom_points]
  dsimp only [pointEquiv, MulEquiv.trans_apply]
  rw [MulEquiv.apply_symm_apply]
  dsimp only [AffineWeil.baseChangeTensorPointsEquiv, MulEquiv.trans_apply]
  erw [hy']
  change Lie.affineMap G (DualNumberBaseChange.tensorTo F K)
      (genericTensorPointsEquiv A F O K M (dualF F)
        (AffineWeil.pointsEquiv A O M.group (dualF F : Type u)
          ((P).group.affinePointMap (CommAlgCat.ofHom (dualTest A F)) X.toMul.val))) = _
  erw [AffineWeil.pointsEquiv_naturality A O M.group (dualTest A F) X.toMul.val]
  let x := AffineWeil.pointsEquiv A O M.group (D A) X.toMul.val
  change G.affinePointMap (CommAlgCat.ofHom (DualNumberBaseChange.tensorTo F K))
      (affinePointsBaseChangeMulEquiv O K (K ⊗[F] D F) M.group
        (M.group.affinePointMap
          (CommAlgCat.ofHom (coefficientEquiv A F O K (dualF F)).toAlgHom)
          (M.group.affinePointMap
            (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := O) O (dualTest A F))) x)) ≫
        M.genericIso.hom.hom.hom) = _
  have htarget (p : M.genericFibre.affinePoints (CommAlgCat.of K (K ⊗[F] D F))) :
      G.affinePointMap (CommAlgCat.ofHom (DualNumberBaseChange.tensorTo F K))
          (p ≫ M.genericIso.hom.hom.hom) =
        M.genericFibre.affinePointMap (CommAlgCat.ofHom (DualNumberBaseChange.tensorTo F K)) p ≫
          M.genericIso.hom.hom.hom := by
    simp only [affinePointMap_apply, Category.assoc]
  rw [htarget, affinePointsBaseChangeMulEquiv_naturality]
  have hcoeff :
      (M.group.affinePointMap (CommAlgCat.ofHom
        ((DualNumberBaseChange.tensorTo F K).restrictScalars O))).comp
        ((M.group.affinePointMap
          (CommAlgCat.ofHom (coefficientEquiv A F O K (dualF F)).toAlgHom)).comp
          (M.group.affinePointMap (CommAlgCat.ofHom
            (Algebra.TensorProduct.lTensor (S := O) O (dualTest A F))))) =
      (M.group.affinePointMap (CommAlgCat.ofHom (dmap O K))).comp
        (M.group.affinePointMap (CommAlgCat.ofHom (X := O ⊗[A] D A) (Y := D O)
          (DualNumberBaseChange.tensorTo A O))) := by
    rw [← affinePointMap_comp, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp,
      ← CommAlgCat.ofHom_comp]
    rw [← AlgHom.comp_assoc, coefficientEquiv_dualNumber, CommAlgCat.ofHom_comp,
      affinePointMap_comp]
  have hcoeff' := DFunLike.congr_fun hcoeff x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply] at hcoeff'
  erw [hcoeff']
  let Z := AffineWeil.dualNumberKernelEquiv A O M.group X.toMul
  let T := lieKernelMap M.group (Algebra.ofId O K) Z
  let t := ((Lie.kernelBaseChangeLinearEquiv O K M.group K).symm (Additive.ofMul T)).toMul
  change affinePointsBaseChangeMulEquiv O K (D K) M.group T.val ≫ M.genericIso.hom.hom.hom =
    t.val ≫ M.genericIso.hom.hom.hom
  congr 1

/-- A generic tangent vector belongs to the restricted integral Lie lattice
exactly when its coefficient tangent vector is integral. -/
theorem mem_lieLattice_iff_dualNumberKernelEquiv (Y : GenericLie A W) :
    letI := genericFinite A F O K
    Y ∈ (P).lieLattice ↔
      (GenericLie.equiv O G).symm
        (Additive.ofMul (AffineWeil.dualNumberKernelEquiv F K G
          (GenericLie.equiv A W Y).toMul)) ∈ M.lieLattice := by
  let := genericFinite A F O K
  change (∃ X, (P).lieMap X = Y) ↔ _
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨Additive.ofMul (AffineWeil.dualNumberKernelEquiv A O M.group X.toMul), ?_⟩
    apply (GenericLie.equiv O G).injective
    apply Additive.toMul.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (dualNumberKernelEquiv_lieMap A F O K M X).symm
  · rintro ⟨X, hX⟩
    refine ⟨Additive.ofMul ((AffineWeil.dualNumberKernelEquiv A O M.group).symm X.toMul), ?_⟩
    apply (GenericLie.equiv A W).injective
    apply Additive.toMul.injective
    apply (AffineWeil.dualNumberKernelEquiv F K G).injective
    rw [dualNumberKernelEquiv_lieMap]
    simp only [toMul_ofMul, MulEquiv.apply_symm_apply, ofMul_toMul, hX,
      LinearEquiv.apply_symm_apply]

end Langlands.GroupScheme.IntegralModel.AffineWeilGeneric
