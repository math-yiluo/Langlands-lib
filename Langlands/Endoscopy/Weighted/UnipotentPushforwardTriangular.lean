import Langlands.Endoscopy.Weighted.UnipotentPushforwardChart
import Langlands.Endoscopy.Weighted.UnipotentLieCoordinates
import Langlands.GroupScheme.IntegralModel.DynamicUnipotentTransport
import Langlands.GroupScheme.Dynamic.UnipotentLeviCommutator
import Langlands.GroupScheme.Lie.DualCommutator

/-! # Triangularity of the map `u ↦ Ad(u⁻¹) Z - Z` in polynomial coordinates -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Endoscopy.Weighted.UnipotentPushforward

open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
open GroupScheme.GaloisPointComparison GroupScheme.Corepresented.UnipotentPrimitive
open GroupScheme.IntegralModel.DynamicUnipotent

section DualTo

variable {F : Type u} [Field F] [ValuativeRel F]

/-- The algebra map `F[ε] → F[ε][δ]` that is the identity on `F` and sends `ε` to a
square-zero element `s`. -/
abbrev dualLiftF (s : DualNumber (DualNumber F)) (hs : s * s = 0) :
    DualNumber F →ₐ[CommRingCat.of F] DualNumber (DualNumber F) :=
  GroupScheme.Lie.dualLift (A := F) (CommRingCat.of F)
    (Algebra.ofId (CommRingCat.of F) (DualNumber (DualNumber F))) s hs

/-- The algebra map `F[ε] → F[ε][δ]` over `𝒪` that is the identity on `F` and sends `ε` to a
square-zero element `s`. -/
def dualTo (s : DualNumber (DualNumber F)) (hs : s * s = 0) :
    dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F) ⟶
      dualAlg (dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F)) :=
  CommAlgCat.ofHom ((dualLiftF s hs :
      DualNumber F →ₐ[F] DualNumber (DualNumber F)).restrictScalars ↥𝒪[F])

theorem dualTo_apply (s : DualNumber (DualNumber F)) (hs : s * s = 0) (a : DualNumber F) :
    (dualTo s hs).hom a = dualLiftF s hs a := rfl

theorem dualTo_inr (s : DualNumber (DualNumber F)) (hs : s * s = 0) (a : F) :
    (dualTo s hs).hom (TrivSqZeroExt.inr a) =
      s * TrivSqZeroExt.inl (TrivSqZeroExt.inl a) := by
  rw [dualTo_apply, dualLiftF, GroupScheme.Lie.dualLift_inr]
  rfl

/-- Sending `ε` to `ε` is the inclusion of constants `F[ε] → F[ε][δ]`. -/
theorem dualTo_eps
    (hε : (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) : DualNumber (DualNumber F)) *
      TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) = 0) :
    dualTo _ hε = dualConstHom (dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F)) := by
  have h : (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr (1 : F) : DualNumber F) :
          DualNumber (DualNumber F)) hε :
        DualNumber F →ₐ[F] DualNumber (DualNumber F)) =
        TrivSqZeroExt.inlAlgHom F (DualNumber F) (DualNumber F) := by
    apply DualNumber.algHom_ext
    rw [DualNumber.eps, dualLiftF, GroupScheme.Lie.dualLift_inr, map_one, mul_one]
    rfl
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun h x

end DualTo

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] (M : GroupScheme.IntegralModel ↥𝒪[F] F G)
  (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [IsAffineHom (M.cellLevi χ).X.hom]

local instance unipotentPushforwardTriangularAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

/-- The image in the coordinates of `M` of a vector `Z` of the Levi Lie algebra: a point over
the dual numbers. -/
def leviPoint (z : RationalLie.Space (M.cellLevi χ)) :
    (GroupScheme.AffineCoordinates.functor M.group).obj
      (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) (DualNumber F)) :=
  M.modelTransport (DualNumber F) (Additive.toMul (leviLie M χ z)).val

/-- The point attached to a vector of the Levi Lie algebra lies in the centralizer of the
cocharacter of the model. -/
theorem leviPoint_mem (z : RationalLie.Space (M.cellLevi χ)) :
    leviPoint M χ z ∈ GroupScheme.Corepresented.affineSubgroups
      (GroupScheme.Dynamic.centralizer (GroupScheme.Dynamic.Affine.cocharacter χ))
      (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) (DualNumber F)) := by
  refine M.modelTransport_mem_centralizer (DualNumber F) χ _ ?_
  have h := (GroupScheme.Dynamic.Affine.isRepresentedBy_centralizerHom
    (M.genericCocharacter χ)).2
  change _ ∈ (GroupScheme.Dynamic.centralizer (M.genericCocharacter χ)).carrier _
  rw [← h]
  exact ⟨(Additive.toMul z).val, rfl⟩

variable [TopologicalSpace F] [Smooth M.group.X.hom]

attribute [local instance] isAffine_unipotentScheme

/-- The commutator `u⁻¹ (z u z⁻¹)` of the point `z` attached to a Levi vector with the constant
dual point of the point `u` of the corepresented dynamic unipotent group corresponding to `t`. -/
def commPoint (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :
    (unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).obj
      (dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F)) :=
  leviComm _ (leviPoint M χ z) (leviPoint_mem M χ z)
    ((unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).map (dualConstHom _)
      ((subgroupMulEquiv M χ).symm t))

/-- In the coordinates of `M`, the vector `Ad(t⁻¹) Z - Z` is the commutator point. -/
theorem modelTransport_smul_sub (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :
    M.modelTransport (DualNumber F) (Additive.toMul
        ((t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z)).val =
      (commPoint M χ z t).val := by
  set Z := leviLie M χ z
  set c := GroupScheme.Lie.constant G
    (GroupScheme.AffineWeil.sectionsCoeffEquiv F G (t : GroupScheme.rationalPoints G))
  have hN : (Additive.toMul ((t : GroupScheme.rationalPoints G)⁻¹ • Z - Z)).val =
      c⁻¹ * (Additive.toMul Z).val * c * ((Additive.toMul Z).val)⁻¹ := by
    rw [toMul_sub, Subgroup.coe_div, div_eq_mul_inv]
    change (GroupScheme.adjoint G F (GroupScheme.AffineWeil.sectionsCoeffEquiv F G
      (t : GroupScheme.rationalPoints G)⁻¹) Z).toMul.val * _ = _
    rw [GroupScheme.adjoint_val, map_inv, map_inv, inv_inv]
  have hc : M.modelTransport (DualNumber F) c =
      ((unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).map (dualConstHom _)
        ((subgroupMulEquiv M χ).symm t)).val := by
    have h := M.modelTransport_map (L := F) (L' := DualNumber F) (TrivSqZeroExt.inlAlgHom F F F)
      (rationalCoeffEquiv F G (t : GroupScheme.rationalPoints G))
    rw [modelTransport_subgroupMulEquiv_symm] at h
    exact h
  rw [hN, map_mul, map_mul, map_mul, map_inv, map_inv, hc, commPoint, leviComm_val]
  change _ = _ * (M.modelTransport (DualNumber F) (Additive.toMul Z).val * _ *
    (M.modelTransport (DualNumber F) (Additive.toMul Z).val)⁻¹)
  simp only [mul_assoc]

omit [TopologicalSpace F] [Smooth M.group.X.hom] in
/-- The point attached to a Levi vector reduces to the identity. -/
theorem map_fst_leviPoint (z : RationalLie.Space (M.cellLevi χ)) :
    (GroupScheme.AffineCoordinates.functor M.group).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of ↥𝒪[F]) F F))
      (leviPoint M χ z) = 1 := by
  have h := M.modelTransport_map (L := DualNumber F) (L' := F) (TrivSqZeroExt.fstHom F F F)
    (Additive.toMul (leviLie M χ z)).val
  have h1 : G.affinePointMap (CommAlgCat.ofHom (TrivSqZeroExt.fstHom F F F))
      (Additive.toMul (leviLie M χ z)).val = 1 := (Additive.toMul (leviLie M χ z)).property
  rw [h1, map_one] at h
  exact h.symm

/-- The commutator point reduces to the identity. -/
theorem map_fst_commPoint (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :
    (unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of ↥𝒪[F]) F F))
      (commPoint M χ z t) = 1 := by
  rw [commPoint, map_leviComm]
  apply Subtype.ext
  rw [leviComm_val]
  erw [map_fst_leviPoint M χ z]
  simp

variable [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
  {n : ℕ} {d : Fin n → ℕ} {y : Fin n → coordAlgebra M χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]] coordAlgebra M χ))
  (hd : ∀ j, 0 < d j)
  (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
    (GroupScheme.Corepresented.isGrading_unipCoaction (GroupScheme.Dynamic.Affine.cocharacter χ))
    (d j))

attribute [local instance] isAffineHom_unipotentGroup

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] [IsAffineHom (M.cellLevi χ).X.hom]
  [TopologicalSpace F] [Smooth M.group.X.hom]
  [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom] in
include hy in
/-- Points of the corepresented dynamic unipotent group with the same `y`-coordinates agree. -/
theorem unipotent_ext {A : CommAlgCat.{u} (CommRingCat.of ↥𝒪[F])}
    {p q : (unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).obj A}
    (h : ∀ j, GroupScheme.Corepresented.coord
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) p (y j) =
        GroupScheme.Corepresented.coord
          (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) q (y j)) :
    p = q :=
  GroupScheme.Corepresented.coord_injective _
    (algHom_ext_of_aeval_surjective (GroupScheme.Dynamic.Affine.cocharacter χ) hy.2 h)

variable (y) in
/-- The linear coordinates of `Ad(t⁻¹) Z - Z`: the `ε`-parts of the `y`-coordinates of the
commutator point. -/
def commVector (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) : Fin n → F :=
  fun k => (GroupScheme.Corepresented.coord
    (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ))
    (commPoint M χ z t) (y k)).snd

omit [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
  (M.genericCocharacter χ)).X.hom] in
include hd hhom in
/-- The `y`-coordinates of the commutator point are `ε` times the linear coordinates. -/
theorem coord_commPoint (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) (k : Fin n) :
    GroupScheme.Corepresented.coord
        (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ))
        (commPoint M χ z t) (y k) =
      TrivSqZeroExt.inr (commVector M χ y z t k) := by
  refine TrivSqZeroExt.ext ?_ rfl
  have h := congrArg (fun p => GroupScheme.Corepresented.coord
    (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) p (y k))
    (map_fst_commPoint M χ z t)
  simp only [GroupScheme.Corepresented.coord_map, AlgHom.comp_apply,
    CommAlgCat.hom_ofHom] at h
  exact h.trans (coord_one_y d hhom hd k)

include hd hhom in
/-- **The vector `Ad(t⁻¹) Z - Z` in linear coordinates.** -/
theorem unipotentLieEquiv_commVector (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :
    (unipotentLieEquiv M χ hy (commVector M χ y z t) : RationalLie.Space G) =
      (t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (M.modelTransport (DualNumber F)).injective
  rw [modelTransport_unipotentLieEquiv, modelTransport_smul_sub]
  refine congrArg Subtype.val (unipotent_ext M χ hy (fun j => ?_))
  rw [coord_lieKernelPoint M χ hy d hd hhom, LinearEquiv.apply_symm_apply,
    coord_commPoint M χ hd hhom]

omit [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [TopologicalSpace F] [Smooth M.group.X.hom] [IsAffineHom (M.cellLevi χ).X.hom]
  [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom] in
/-- Change of coefficients along `ε ↦ s`, in the coordinates of `M`. -/
theorem modelTransport_dualLift (s : DualNumber (DualNumber F)) (hs : s * s = 0)
    (p : G.affinePoints (CommAlgCat.of (CommRingCat.of F) (DualNumber F))) :
    M.modelTransport (DualNumber (DualNumber F)) (G.affinePointMap (CommAlgCat.ofHom
        (dualLiftF s hs : DualNumber F →ₐ[F] DualNumber (DualNumber F))) p) =
      (GroupScheme.AffineCoordinates.functor M.group).map (dualTo s hs)
        (M.modelTransport (DualNumber F) p) :=
  M.modelTransport_map (DualNumber F) _ p

omit [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [TopologicalSpace F] [Smooth M.group.X.hom] [IsAffineHom (M.cellLevi χ).X.hom]
  [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom] in
set_option maxHeartbeats 1600000 in
/-- `modelTransport_dualLift`, for the change of coefficients of the Lie algebra API. -/
theorem modelTransport_affineMap_dualLift (s : DualNumber (DualNumber F)) (hs : s * s = 0)
    (p : GroupScheme.Lie.AffinePoints G (DualNumber F)) :
    M.modelTransport (DualNumber (DualNumber F))
        (GroupScheme.Lie.affineMap G (dualLiftF s hs) p) =
      (GroupScheme.AffineCoordinates.functor M.group).map (dualTo s hs)
        (M.modelTransport (DualNumber F) p) :=
  modelTransport_dualLift M s hs p

variable [IsNonarchimedeanLocalField F]

attribute [local instance] Langlands.Endoscopy.Weighted.unipotentPointTop
  Langlands.Endoscopy.Weighted.lieSpaceTop

set_option maxHeartbeats 1600000 in
include hd hhom in
/-- **The commutator with a Levi vector in two infinitesimal directions.** If the
`y`-coordinates of `P` are `δ w`, then the commutator of `P` with the point of `Z` in the
direction `ε` has `y`-coordinates `εδ` times the linear coordinates of `[Z, W]`, `W = ℓ w`. -/
theorem coord_leviComm_bracket (z : RationalLie.Space (M.cellLevi χ))
    (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ)
    (w : Fin n → F)
    (P : (unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).obj
      (dualAlg (dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F))))
    (hP : ∀ j, GroupScheme.Corepresented.coord
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) P (y j) =
        TrivSqZeroExt.inr (TrivSqZeroExt.inl (w j)))
    (k : Fin n) :
    GroupScheme.Corepresented.coord
        (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ))
        (leviComm _ ((GroupScheme.AffineCoordinates.functor M.group).map (dualConstHom _)
          (leviPoint M χ z)) (map_mem_affineSubgroups _ _ (leviPoint_mem M χ z)) P) (y k) =
      TrivSqZeroExt.inr (TrivSqZeroExt.inr ((lieCoordinates M χ hy).symm
        ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy w)) k)) := by
  set c := (lieCoordinates M χ hy).symm
    ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy w)) with hc_def
  have hc : (unipotentLieEquiv M χ hy c : RationalLie.Space G) =
      ⁅leviLie M χ z, (unipotentLieEquiv M χ hy w : RationalLie.Space G)⁆ :=
    congrArg Subtype.val ((lieCoordinates M χ hy).apply_symm_apply
      ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy w)))
  have hδ : (TrivSqZeroExt.inr 1 : DualNumber (DualNumber F)) * TrivSqZeroExt.inr 1 = 0 :=
    TrivSqZeroExt.inr_mul_inr _ _ _
  have hε : (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) : DualNumber (DualNumber F)) *
      TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) = 0 := by
    ext <;> simp
  have hεδ : ((TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) : DualNumber (DualNumber F)) *
      TrivSqZeroExt.inr 1) * (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) * TrivSqZeroExt.inr 1) =
        0 := by
    ext <;> simp
  have hcomm := GroupScheme.Lie.commutator_dualLift (A := F) (S := DualNumber (DualNumber F)) G
    (Algebra.ofId (CommRingCat.of F) (DualNumber (DualNumber F)))
    (TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)) hδ hε hεδ
    (Additive.toMul (unipotentLieEquiv M χ hy w : RationalLie.Space G))
    (Additive.toMul (leviLie M χ z))
  simp only [ofMul_toMul] at hcomm
  rw [← hc] at hcomm
  have key : (M.modelTransport (DualNumber (DualNumber F)) (GroupScheme.Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inr 1) hδ)
        (Additive.toMul (unipotentLieEquiv M χ hy w : RationalLie.Space G)).val))⁻¹ *
      M.modelTransport (DualNumber (DualNumber F)) (GroupScheme.Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)) hε)
        (Additive.toMul (leviLie M χ z)).val) *
      M.modelTransport (DualNumber (DualNumber F)) (GroupScheme.Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inr 1) hδ)
        (Additive.toMul (unipotentLieEquiv M χ hy w : RationalLie.Space G)).val) *
      (M.modelTransport (DualNumber (DualNumber F)) (GroupScheme.Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)) hε)
        (Additive.toMul (leviLie M χ z)).val))⁻¹ =
      M.modelTransport (DualNumber (DualNumber F)) (GroupScheme.Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) * TrivSqZeroExt.inr 1) hεδ)
        (Additive.toMul (unipotentLieEquiv M χ hy c : RationalLie.Space G)).val) := by
    have h := congrArg (M.modelTransport (DualNumber (DualNumber F))) hcomm
    simp only [map_mul, map_inv] at h
    exact h
  rw [modelTransport_affineMap_dualLift, modelTransport_affineMap_dualLift,
    modelTransport_affineMap_dualLift, modelTransport_unipotentLieEquiv,
    modelTransport_unipotentLieEquiv] at key
  have hPeq : P = (unipotentFunctor _).map (dualTo _ hδ) (GroupScheme.Corepresented.lieKernelPoint
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) F
      ((modelLieCoordEquiv M χ hy F).symm w)) := by
    apply unipotent_ext M χ hy
    intro j
    rw [hP, GroupScheme.Corepresented.coord_map, AlgHom.comp_apply,
      coord_lieKernelPoint M χ hy d hd hhom, LinearEquiv.apply_symm_apply, dualTo_inr]
    ext <;> simp
  have hL : leviComm _ ((GroupScheme.AffineCoordinates.functor M.group).map (dualConstHom _)
      (leviPoint M χ z)) (map_mem_affineSubgroups _ _ (leviPoint_mem M χ z)) P =
        (unipotentFunctor _).map (dualTo _ hεδ) (GroupScheme.Corepresented.lieKernelPoint
          (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) F
          ((modelLieCoordEquiv M χ hy F).symm c)) := by
    apply Subtype.ext
    rw [leviComm_val, hPeq, ← dualTo_eps hε]
    refine Eq.trans ?_ key
    simp only [mul_assoc]
    rfl
  rw [hL, GroupScheme.Corepresented.coord_map, AlgHom.comp_apply,
    coord_lieKernelPoint M χ hy d hd hhom, LinearEquiv.apply_symm_apply, dualTo_inr]
  ext <;> simp

omit [IsAffineHom G.X.hom] [IsAffineHom (M.cellLevi χ).X.hom] [TopologicalSpace F]
  [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
  [IsNonarchimedeanLocalField F] in
include hy hd hhom in
/-- A point over `F[ε][δ]` whose `y`-coordinates are `δ w`. -/
theorem exists_coord_eq_inr_inl (w : Fin n → F) :
    ∃ P : (unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).obj
        (dualAlg (dualAlg (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F))),
      ∀ j, GroupScheme.Corepresented.coord
        (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) P (y j) =
          TrivSqZeroExt.inr (TrivSqZeroExt.inl (w j)) := by
  refine ⟨(unipotentFunctor _).map
    (dualTo (TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr_mul_inr _ _ _))
    (GroupScheme.Corepresented.lieKernelPoint
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) F
      ((modelLieCoordEquiv M χ hy F).symm w)), fun j => ?_⟩
  rw [GroupScheme.Corepresented.coord_map, AlgHom.comp_apply,
    coord_lieKernelPoint M χ hy d hd hhom, LinearEquiv.apply_symm_apply, dualTo_inr]
  ext <;> simp

include hd hhom in
/-- **`ad Z` preserves the filtration by degrees.** If the coordinates of `w` vanish in degrees
at most `i`, so do the coordinates of `[Z, ℓ w]`. -/
theorem lieCoordinates_symm_ad_eq_zero (z : RationalLie.Space (M.cellLevi χ))
    (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ)
    (w : Fin n → F) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n) (hk : d k ≤ i) :
    (lieCoordinates M χ hy).symm
      ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy w)) k = 0 := by
  obtain ⟨P, hP⟩ := exists_coord_eq_inr_inl M χ hy hd hhom w
  have h := coord_leviComm_eq_zero hy d hhom hd
    ((GroupScheme.AffineCoordinates.functor M.group).map (dualConstHom _) (leviPoint M χ z))
    (map_mem_affineSubgroups _ _ (leviPoint_mem M χ z)) i P
    (fun j hj => by rw [hP, hw j hj]; ext <;> simp) k hk
  rw [coord_leviComm_bracket M χ hy hd hhom z hu w P hP k] at h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (TrivSqZeroExt.snd x)) h
  simpa using h'

include hy hd hhom in
/-- The vector `Ad(t⁻¹) Z - Z` lies in `𝔲`. -/
theorem smul_sub_mem_unipotentLie (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :
    (t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z ∈ unipotentLie M χ := by
  rw [← unipotentLieEquiv_commVector M χ hy hd hhom z t, ← lieCoordinates_apply_coe M χ hy]
  exact (lieCoordinates M χ hy _).property

include hd hhom in
/-- The linear coordinates of `Ad(t⁻¹) Z - Z` are `commVector`. -/
theorem lieCoordinates_symm_smul_sub (z : RationalLie.Space (M.cellLevi χ))
    (t : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))
    (h : (t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z ∈
      unipotentLie M χ) :
    (lieCoordinates M χ hy).symm ⟨_, h⟩ = commVector M χ y z t := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [lieCoordinates_apply_coe]
  exact (unipotentLieEquiv_commVector M χ hy hd hhom z t).symm

omit [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
  (M.genericCocharacter χ)).X.hom] in
/-- **Continuity.** In polynomial coordinates on `U(F)`, the linear coordinates of
`Ad(t⁻¹) Z - Z` are polynomial functions, hence continuous. -/
theorem continuous_commVector (z : RationalLie.Space (M.cellLevi χ)) :
    Continuous fun v : Fin n → F =>
      commVector M χ y z (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v) := by
  obtain ⟨Q, hQ⟩ := exists_poly_leviComm (A := CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F)
    (GroupScheme.Dynamic.Affine.cocharacter χ) hy (leviPoint M χ z) (leviPoint_mem M χ z)
  have h : (fun v : Fin n → F => commVector M χ y z
      (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v)) =
        fun v k => MvPolynomial.eval v (Q k) := by
    funext v k
    simp only [commVector, commPoint]
    rw [hQ]
    refine congrArg (fun f => MvPolynomial.eval f (Q k)) (funext fun j => ?_)
    rw [← GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates_symm_apply M χ hy,
      Homeomorph.symm_apply_apply]
  rw [h]
  exact continuous_pi fun k => MvPolynomial.continuous_eval (Q k)

/-- The linear coordinates of `[Z, ℓ w]` are additive in `w`. -/
theorem lieCoordinates_symm_ad_add (z : RationalLie.Space (M.cellLevi χ))
    (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ)
    (a b : Fin n → F) :
    (lieCoordinates M χ hy).symm
        ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy (a + b))) =
      (lieCoordinates M χ hy).symm
          ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy a)) +
        (lieCoordinates M χ hy).symm
          ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy b)) := by
  rw [ContinuousLinearEquiv.map_add, LinearMap.map_add, ContinuousLinearEquiv.map_add]

set_option maxHeartbeats 1600000 in
include hd hhom in
/-- **Triangularity of `t ↦ Ad(t⁻¹) Z - Z`.** If the coordinates of `w` vanish in degrees at
most `i`, then in degrees at most `i + 1` the linear coordinates of `Ad(t⁻¹) Z - Z` at the point
with coordinates `v + w` are those at `v` plus those of `[Z, ℓ w]`. -/
theorem commVector_subgroupCoordinates_add (z : RationalLie.Space (M.cellLevi χ))
    (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ)
    (v w : Fin n → F) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n) (hk : d k ≤ i + 1) :
    commVector M χ y z (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy
        (v + w)) k =
      commVector M χ y z (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v)
          k +
        (lieCoordinates M χ hy).symm
          ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (lieCoordinates M χ hy w)) k := by
  obtain ⟨u', hu'⟩ : ∃ u', (subgroupMulEquiv M χ).symm
      (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy (v + w)) =
        (subgroupMulEquiv M χ).symm
          (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v) * u' :=
    ⟨_, (mul_inv_cancel_left _ _).symm⟩
  -- The coordinates of `u'` are those of `w` in degrees at most `i + 1`.
  have hcu : ∀ j, d j ≤ i + 1 → GroupScheme.Corepresented.coord
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ)) u' (y j) = w j := by
    intro j hj
    have h : (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy).symm
        ((GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v)⁻¹ *
          GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy (v + w)) j =
        (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy).symm
          ((GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v)⁻¹ *
            GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy v) j + w j :=
      symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv M χ)
        (GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates M χ hy).toEquiv
        (fun h j => GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates_symm_apply
          M χ hy h j) _ v w i hw j hj
    rw [inv_mul_cancel, GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates_symm_apply,
      GroupScheme.IntegralModel.DynamicUnipotent.subgroupCoordinates_symm_apply, map_one,
      coord_one_y d hhom hd j, zero_add, map_mul, map_inv, hu', inv_mul_cancel_left] at h
    exact h
  have hv : ∀ j, d j ≤ i → GroupScheme.Corepresented.coord
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ))
      ((unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).map (dualConstHom _) u')
        (y j) = 0 := by
    intro j hj
    rw [GroupScheme.Corepresented.coord_map, AlgHom.comp_apply, hcu j (by omega), hw j hj,
      map_zero]
  simp only [commVector, commPoint]
  rw [hu', map_mul, coord_leviComm_mul hy d hhom hd (leviPoint M χ z) (leviPoint_mem M χ z)
    _ _ i hv k hk, TrivSqZeroExt.snd_add]
  congr 1
  -- The commutator with `u'` in degrees at most `i + 1` is the bracket with its degree-`i + 1`
  -- part `w'`.
  let w' : Fin n → F := fun j => if d j = i + 1 then w j else 0
  have hP : ∀ j, GroupScheme.Corepresented.coord
      (unipotentCorepresentation (GroupScheme.Dynamic.Affine.cocharacter χ))
      (leadDual hy d i ((unipotentFunctor (GroupScheme.Dynamic.Affine.cocharacter χ)).map
        (dualConstHom _) u')) (y j) = TrivSqZeroExt.inr (TrivSqZeroExt.inl (w' j)) := by
    intro j
    rw [coord_leadDual]
    simp only [w']
    split_ifs with hj
    · rw [GroupScheme.Corepresented.coord_map, AlgHom.comp_apply, hcu j hj.le]
      rfl
    · simp only [TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero]
  have hbr := coord_leviComm_bracket M χ hy hd hhom z hu w' _ hP k
  rw [coord_leviComm_leadDual hy d hhom hd (leviPoint M χ z) (leviPoint_mem M χ z) i _ hv k hk]
    at hbr
  rw [TrivSqZeroExt.inr_injective hbr, TrivSqZeroExt.snd_inr]
  have h0 := lieCoordinates_symm_ad_eq_zero M χ hy hd hhom z hu (w - w') (i + 1)
    (fun j hj => by
      simp only [Pi.sub_apply, w']
      split_ifs with h
      · exact sub_self _
      · rw [hw j (by omega), sub_zero]) k hk
  have hw' : w = w' + (w - w') := (add_sub_cancel w' w).symm
  rw [hw', lieCoordinates_symm_ad_add M χ hy z hu w' (w - w'), Pi.add_apply, h0, add_zero]

end Transport

end Langlands.Endoscopy.Weighted.UnipotentPushforward
