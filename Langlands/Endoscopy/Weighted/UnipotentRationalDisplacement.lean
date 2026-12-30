import Langlands.GroupScheme.Dynamic.UnipotentRationalCoordinates
import Langlands.Endoscopy.Weighted.UnipotentPushforwardChart
import Langlands.Endoscopy.Weighted.UnipotentBijectionProof
import Langlands.Endoscopy.Weighted.UnipotentLieCoordinates
import Langlands.Endoscopy.Weighted.LeviBracketProof
import Langlands.GroupScheme.Lie.DualCommutator
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # The displacement `u ↦ Ad(u⁻¹) Z - Z` on the rational points of a dynamic radical

Let `G` be a smooth affine group over a field `F`, `ν` a cocharacter of `G`, `U = U_G(ν)` its
dynamic unipotent subgroup with Lie algebra `𝔲 ⊆ 𝔤`, and `Z` a vector of the Lie algebra of
the centralizer `Z_G(ν)`. In homogeneous polynomial coordinates of positive degrees on `U`
(`Dynamic.RationalCoordinates.exists_coordinates`) and the induced linear coordinates on `𝔲`,
the map `u ↦ Ad(u⁻¹) Z - Z` from `U(F)` to `𝔲` is triangular with linear part `ad Z`: this is
the field-level form of the computation made for integral models in
`Langlands.Endoscopy.Weighted.UnipotentPushforwardTriangular`, with the corepresented model of
`G` itself in place of an integral model. When `ad Z` is injective on `𝔲` and `F` is a
nonarchimedean local field, the map is a continuous bijection `U(F) → 𝔲`
(`continuous_bijOn_displacement`), also when `U(F)` is read through any representative of the
dynamic unipotent subgroup functor (`continuous_bijOn_displacement_of_isRepresentedBy`). -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Endoscopy.Weighted.RationalDisplacement

open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
open GroupScheme GroupScheme.Corepresented GroupScheme.Corepresented.UnipotentPrimitive
open GroupScheme.Dynamic.GradedCoordinates GroupScheme.Dynamic.RationalCoordinates
open MeasureTheory

section DualTo

variable {F : Type u} [Field F]

/-- The algebra map `F[ε] → F[ε][δ]` that is the identity on `F` and sends `ε` to a
square-zero element `s`. -/
abbrev dualLiftF (s : DualNumber (DualNumber F)) (hs : s * s = 0) :
    DualNumber F →ₐ[CommRingCat.of F] DualNumber (DualNumber F) :=
  GroupScheme.Lie.dualLift (A := F) (CommRingCat.of F)
    (Algebra.ofId (CommRingCat.of F) (DualNumber (DualNumber F))) s hs

/-- The algebra map `F[ε] → F[ε][δ]` sending `ε` to a square-zero element `s`, as a morphism
of test algebras. -/
def dualTo (s : DualNumber (DualNumber F)) (hs : s * s = 0) :
    dualAlg (baseTest F) ⟶ dualAlg (dualAlg (baseTest F)) :=
  CommAlgCat.ofHom (dualLiftF s hs)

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
    dualTo _ hε = dualConstHom (dualAlg (baseTest F)) := by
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

section Levi

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The Lie algebra `𝔲` of the dynamic unipotent subgroup `U_G(ν)`, as the image in `𝔤` of the
differential of its inclusion. -/
abbrev radical [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] :
    Submodule F (RationalLie.Space G) :=
  LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F)

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] in
/-- A rational point of `G`, as a point with coefficients in the base test algebra. -/
theorem sectionsCoeffEquiv_eq (g : rationalPoints G) :
    (AffineWeil.sectionsCoeffEquiv F G g : G.affinePoints (baseTest F)) =
      toBase (baseTest F) ≫ g := by
  have h : (ringTestSelfIso F).hom = toBase (baseTest F) :=
    (Over.mkIdTerminal (X := Spec (CommRingCat.of F))).hom_ext _ _
  rw [← h]
  rfl

variable (G) in
/-- The point over the dual numbers of the corepresented model attached to a vector `Z` of the
Lie algebra. -/
def leviPoint (Z : RationalLie.Space G) : (AffineCoordinates.functor G).obj (dualTest F) :=
  modelPoint G (dualTest F) (Additive.toMul Z).val

variable {ν} {Z : RationalLie.Space G} (hZ : Z ∈ (Dynamic.centralizer ν).lie F)

set_option linter.unusedSectionVars false in
include hZ in
/-- The point of a vector of the Lie algebra of the centralizer lies in the centralizer of the
cocharacter of the model. -/
theorem leviPoint_mem :
    leviPoint G Z ∈ affineSubgroups (Dynamic.centralizer (Dynamic.Affine.cocharacter ν))
      (dualTest F) :=
  (modelPoint_mem_centralizer_iff G ν (Additive.toMul Z).val).2 hZ

/-- The commutator `u⁻¹ (z u z⁻¹)` of the point `z` of `Z` with the constant dual point of the
point `u` of the corepresented dynamic unipotent group corresponding to `t`. -/
def commPoint (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    (unipotentFunctor (Dynamic.Affine.cocharacter ν)).obj (dualAlg (baseTest F)) :=
  leviComm _ (leviPoint G Z) (leviPoint_mem hZ)
    ((unipotentFunctor (Dynamic.Affine.cocharacter ν)).map (dualConstHom _)
      ((subgroupMulEquiv G ν).symm t))

/-- In the corepresented model, the vector `Ad(t⁻¹) Z - Z` is the commutator point. -/
theorem modelPoint_smul_sub
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    modelPoint G (dualTest F) (Additive.toMul ((t : rationalPoints G)⁻¹ • Z - Z)).val =
      (commPoint hZ t).val := by
  set c := Lie.constant G (AffineWeil.sectionsCoeffEquiv F G (t : rationalPoints G))
  have hN : (Additive.toMul ((t : rationalPoints G)⁻¹ • Z - Z)).val =
      c⁻¹ * (Additive.toMul Z).val * c * ((Additive.toMul Z).val)⁻¹ := by
    rw [toMul_sub, Subgroup.coe_div, div_eq_mul_inv]
    change (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G
      (t : rationalPoints G)⁻¹) Z).toMul.val * _ = _
    rw [GroupScheme.adjoint_val, map_inv, map_inv, inv_inv]
  have hc : modelPoint G (dualTest F) c =
      ((unipotentFunctor (Dynamic.Affine.cocharacter ν)).map (dualConstHom _)
        ((subgroupMulEquiv G ν).symm t)).val := by
    change _ = (AffineCoordinates.functor G).map (dualConstHom _)
      ((subgroupMulEquiv G ν).symm t).val
    rw [subgroupMulEquiv_symm_apply_val, ← modelPoint_naturality, ← sectionsCoeffEquiv_eq]
    rfl
  rw [hN, map_mul, map_mul, map_mul, map_inv, map_inv, hc, commPoint, leviComm_val]
  change _ = _ * (modelPoint G (dualTest F) (Additive.toMul Z).val * _ *
    (modelPoint G (dualTest F) (Additive.toMul Z).val)⁻¹)
  simp only [mul_assoc]

omit [IsAffineHom G.X.hom] in
variable (G) in
/-- The point of a vector of the Lie algebra reduces to the identity. -/
theorem map_fst_leviPoint (Z : RationalLie.Space G) :
    (AffineCoordinates.functor G).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of F) F F)) (leviPoint G Z) = 1 := by
  rw [leviPoint, ← modelPoint_naturality]
  have h1 : (algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of F) F F)).op ≫
        (Additive.toMul Z).val = 1 := (Additive.toMul Z).property
  rw [h1, map_one]

/-- The commutator point reduces to the identity. -/
theorem map_fst_commPoint
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    (unipotentFunctor (Dynamic.Affine.cocharacter ν)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of F) F F)) (commPoint hZ t) = 1 := by
  rw [commPoint, map_leviComm]
  apply Subtype.ext
  rw [leviComm_val]
  erw [map_fst_leviPoint G Z]
  simp

attribute [local instance] isAffineHom_unipotentGroup

variable [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
  {n : ℕ} {d : Fin n → ℕ} {y : Fin n → coordAlgebra G ν}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra G ν))
  (hd : ∀ j, 0 < d j)
  (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
    (isGrading_unipCoaction (Dynamic.Affine.cocharacter ν)) (d j))

variable (y) in
/-- The linear coordinates of `Ad(t⁻¹) Z - Z`: the `ε`-parts of the `y`-coordinates of the
commutator point. -/
def commVector (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    Fin n → F :=
  fun k => (coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν))
    (commPoint hZ t) (y k)).snd

omit [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
include hd hhom in
/-- The `y`-coordinates of the commutator point are `ε` times the linear coordinates. -/
theorem coord_commPoint
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) (k : Fin n) :
    coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) (commPoint hZ t) (y k) =
      TrivSqZeroExt.inr (commVector hZ y t k) := by
  refine TrivSqZeroExt.ext ?_ rfl
  have h := congrArg (fun p => coord
    (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) p (y k)) (map_fst_commPoint hZ t)
  simp only [coord_map, AlgHom.comp_apply, CommAlgCat.hom_ofHom] at h
  exact h.trans (coord_one_y d hhom hd k)

omit [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
include hd hhom in
/-- **The vector `Ad(t⁻¹) Z - Z` in linear coordinates.** -/
theorem unipotentLieEquiv_commVector
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    (unipotentLieEquiv G ν hy (commVector hZ y t) : RationalLie.Space G) =
      (t : rationalPoints G)⁻¹ • Z - Z := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply modelPoint_injective G (dualTest F)
  rw [modelPoint_unipotentLieEquiv, modelPoint_smul_sub hZ]
  refine congrArg Subtype.val (unipotent_ext G ν hy (fun j => ?_))
  rw [coord_lieKernelPoint G ν hy d hd hhom, LinearEquiv.apply_symm_apply,
    coord_commPoint hZ hd hhom]

omit [IsAffineHom G.X.hom] [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
/-- Change of coefficients along `ε ↦ s`, in the corepresented model. -/
theorem modelPoint_affineMap_dualLift (s : DualNumber (DualNumber F)) (hs : s * s = 0)
    (p : Lie.AffinePoints G (DualNumber F)) :
    modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G (dualLiftF s hs) p) =
      (AffineCoordinates.functor G).map (dualTo s hs) (modelPoint G (dualTest F) p) :=
  modelPoint_naturality G (dualTo s hs) p

set_option maxHeartbeats 1600000 in
include hd hhom in
/-- **The commutator with a Levi vector in two infinitesimal directions.** If the
`y`-coordinates of `P` are `δ w`, then the commutator of `P` with the point of `Z` in the
direction `ε` has `y`-coordinates `εδ` times the linear coordinates of `[Z, W]`, `W = ℓ w`. -/
theorem coord_leviComm_bracket
    (hu : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν) (w : Fin n → F)
    (P : (unipotentFunctor (Dynamic.Affine.cocharacter ν)).obj (dualAlg (dualAlg (baseTest F))))
    (hP : ∀ j, coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) P (y j) =
      TrivSqZeroExt.inr (TrivSqZeroExt.inl (w j)))
    (k : Fin n) :
    coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν))
        (leviComm _ ((AffineCoordinates.functor G).map (dualConstHom _) (leviPoint G Z))
          (map_mem_affineSubgroups _ _ (leviPoint_mem hZ)) P) (y k) =
      TrivSqZeroExt.inr (TrivSqZeroExt.inr ((unipotentLieEquiv G ν hy).symm
        ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy w)) k)) := by
  set c := (unipotentLieEquiv G ν hy).symm
    ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy w)) with hc_def
  have hc : (unipotentLieEquiv G ν hy c : RationalLie.Space G) =
      ⁅Z, (unipotentLieEquiv G ν hy w : RationalLie.Space G)⁆ :=
    congrArg Subtype.val ((unipotentLieEquiv G ν hy).apply_symm_apply
      ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy w)))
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
    (Additive.toMul (unipotentLieEquiv G ν hy w : RationalLie.Space G))
    (Additive.toMul Z)
  simp only [ofMul_toMul] at hcomm
  rw [← hc] at hcomm
  have key : (modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inr 1) hδ)
        (Additive.toMul (unipotentLieEquiv G ν hy w : RationalLie.Space G)).val))⁻¹ *
      modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)) hε)
        (Additive.toMul Z).val) *
      modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inr 1) hδ)
        (Additive.toMul (unipotentLieEquiv G ν hy w : RationalLie.Space G)).val) *
      (modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)) hε)
        (Additive.toMul Z).val))⁻¹ =
      modelPoint G (dualAlg (dualAlg (baseTest F))) (Lie.affineMap G
        (dualLiftF (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) * TrivSqZeroExt.inr 1) hεδ)
        (Additive.toMul (unipotentLieEquiv G ν hy c : RationalLie.Space G)).val) := by
    have h := congrArg (modelPoint G (dualAlg (dualAlg (baseTest F)))) hcomm
    simp only [map_mul, map_inv] at h
    exact h
  rw [modelPoint_affineMap_dualLift, modelPoint_affineMap_dualLift,
    modelPoint_affineMap_dualLift, modelPoint_unipotentLieEquiv,
    modelPoint_unipotentLieEquiv] at key
  have hPeq : P = (unipotentFunctor _).map (dualTo _ hδ) (lieKernelPoint
      (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) F
      ((lieCoordEquiv G ν hy).symm w)) := by
    apply unipotent_ext G ν hy
    intro j
    rw [hP, coord_map, AlgHom.comp_apply, coord_lieKernelPoint G ν hy d hd hhom,
      LinearEquiv.apply_symm_apply, dualTo_inr]
    ext <;> simp
  have hL : leviComm _ ((AffineCoordinates.functor G).map (dualConstHom _) (leviPoint G Z))
      (map_mem_affineSubgroups _ _ (leviPoint_mem hZ)) P =
        (unipotentFunctor _).map (dualTo _ hεδ) (lieKernelPoint
          (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) F
          ((lieCoordEquiv G ν hy).symm c)) := by
    apply Subtype.ext
    rw [leviComm_val, hPeq, ← dualTo_eps hε]
    refine Eq.trans ?_ key
    simp only [mul_assoc]
    rfl
  rw [hL, coord_map, AlgHom.comp_apply, coord_lieKernelPoint G ν hy d hd hhom,
    LinearEquiv.apply_symm_apply, dualTo_inr]
  ext <;> simp

omit [IsAffineHom G.X.hom] [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
include hy hd hhom in
/-- A point over `F[ε][δ]` whose `y`-coordinates are `δ w`. -/
theorem exists_coord_eq_inr_inl (w : Fin n → F) :
    ∃ P : (unipotentFunctor (Dynamic.Affine.cocharacter ν)).obj
        (dualAlg (dualAlg (baseTest F))),
      ∀ j, coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) P (y j) =
        TrivSqZeroExt.inr (TrivSqZeroExt.inl (w j)) := by
  refine ⟨(unipotentFunctor _).map
    (dualTo (TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr_mul_inr _ _ _))
    (lieKernelPoint (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) F
      ((lieCoordEquiv G ν hy).symm w)), fun j => ?_⟩
  rw [coord_map, AlgHom.comp_apply, coord_lieKernelPoint G ν hy d hd hhom,
    LinearEquiv.apply_symm_apply, dualTo_inr]
  ext <;> simp

include hZ hd hhom in
/-- **`ad Z` preserves the filtration by degrees.** If the coordinates of `w` vanish in degrees
at most `i`, so do the coordinates of `[Z, ℓ w]`. -/
theorem unipotentLieEquiv_symm_ad_eq_zero
    (hu : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν)
    (w : Fin n → F) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n) (hk : d k ≤ i) :
    (unipotentLieEquiv G ν hy).symm
      ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy w)) k = 0 := by
  obtain ⟨P, hP⟩ := exists_coord_eq_inr_inl hy hd hhom w
  have h := coord_leviComm_eq_zero hy d hhom hd
    ((AffineCoordinates.functor G).map (dualConstHom _) (leviPoint G Z))
    (map_mem_affineSubgroups _ _ (leviPoint_mem hZ)) i P
    (fun j hj => by rw [hP, hw j hj]; ext <;> simp) k hk
  rw [coord_leviComm_bracket hZ hy hd hhom hu w P hP k] at h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (TrivSqZeroExt.snd x)) h
  simpa using h'

include hZ hy hd hhom in
/-- The vector `Ad(t⁻¹) Z - Z` lies in `𝔲`. -/
theorem smul_sub_mem_radical
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    (t : rationalPoints G)⁻¹ • Z - Z ∈ radical ν := by
  rw [← unipotentLieEquiv_commVector hZ hy hd hhom t]
  exact (unipotentLieEquiv G ν hy _).property

include hd hhom in
/-- The linear coordinates of `Ad(t⁻¹) Z - Z` are `commVector`. -/
theorem unipotentLieEquiv_symm_smul_sub
    (t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (h : (t : rationalPoints G)⁻¹ • Z - Z ∈ radical ν) :
    (unipotentLieEquiv G ν hy).symm ⟨_, h⟩ = commVector hZ y t := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  exact (unipotentLieEquiv_commVector hZ hy hd hhom t).symm

/-- The linear coordinates of `[Z, ℓ w]` are additive in `w`. -/
theorem unipotentLieEquiv_symm_ad_add
    (hu : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν) (a b : Fin n → F) :
    (unipotentLieEquiv G ν hy).symm
        ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy (a + b))) =
      (unipotentLieEquiv G ν hy).symm
          ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy a)) +
        (unipotentLieEquiv G ν hy).symm
          ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy b)) := by
  rw [LinearEquiv.map_add, LinearMap.map_add, LinearEquiv.map_add]

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F]

omit [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
/-- **Continuity.** In polynomial coordinates on `U(F)`, the linear coordinates of
`Ad(t⁻¹) Z - Z` are polynomial functions, hence continuous. -/
theorem continuous_commVector :
    Continuous fun v : Fin n → F => commVector hZ y (subgroupCoordinates G ν hy v) := by
  obtain ⟨Q, hQ⟩ := exists_poly_leviComm (A := baseTest F)
    (Dynamic.Affine.cocharacter ν) hy (leviPoint G Z) (leviPoint_mem hZ)
  have h : (fun v : Fin n → F => commVector hZ y (subgroupCoordinates G ν hy v)) =
      fun v k => MvPolynomial.eval v (Q k) := by
    funext v k
    simp only [commVector, commPoint]
    rw [hQ]
    refine congrArg (fun f => MvPolynomial.eval f (Q k)) (funext fun j => ?_)
    rw [← subgroupCoordinates_symm_apply G ν hy, Homeomorph.symm_apply_apply]
  rw [h]
  exact continuous_pi fun k => MvPolynomial.continuous_eval (Q k)

end Topology

set_option maxHeartbeats 1600000 in
include hd hhom in
/-- **Triangularity of `t ↦ Ad(t⁻¹) Z - Z`.** If the coordinates of `w` vanish in degrees at
most `i`, then in degrees at most `i + 1` the linear coordinates of `Ad(t⁻¹) Z - Z` at the point
with coordinates `v + w` are those at `v` plus those of `[Z, ℓ w]`. -/
theorem commVector_add
    (hu : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν)
    (v w : Fin n → F) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n) (hk : d k ≤ i + 1) :
    commVector hZ y ((pointEquiv G ν hy).symm (v + w)) k =
      commVector hZ y ((pointEquiv G ν hy).symm v) k +
        (unipotentLieEquiv G ν hy).symm
          ((LieAlgebra.ad F _ Z).restrict hu (unipotentLieEquiv G ν hy w)) k := by
  obtain ⟨u', hu'⟩ : ∃ u', (subgroupMulEquiv G ν).symm ((pointEquiv G ν hy).symm (v + w)) =
      (subgroupMulEquiv G ν).symm ((pointEquiv G ν hy).symm v) * u' :=
    ⟨_, (mul_inv_cancel_left _ _).symm⟩
  -- The coordinates of `u'` are those of `w` in degrees at most `i + 1`.
  have hcu : ∀ j, d j ≤ i + 1 → coord
      (unipotentCorepresentation (Dynamic.Affine.cocharacter ν)) u' (y j) = w j := by
    intro j hj
    have h : (pointEquiv G ν hy)
        (((pointEquiv G ν hy).symm v)⁻¹ * (pointEquiv G ν hy).symm (v + w)) j =
        (pointEquiv G ν hy) (((pointEquiv G ν hy).symm v)⁻¹ * (pointEquiv G ν hy).symm v) j +
          w j :=
      symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv G ν)
        (pointEquiv G ν hy).symm (fun h j => pointEquiv_apply G ν hy h j) _ v w i hw j hj
    rw [inv_mul_cancel, pointEquiv_apply, pointEquiv_apply, map_one,
      coord_one_y d hhom hd j, zero_add, map_mul, map_inv, hu', inv_mul_cancel_left] at h
    exact h
  have hv : ∀ j, d j ≤ i → coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν))
      ((unipotentFunctor (Dynamic.Affine.cocharacter ν)).map (dualConstHom _) u') (y j) = 0 := by
    intro j hj
    rw [coord_map, AlgHom.comp_apply, hcu j (by omega), hw j hj, map_zero]
  simp only [commVector, commPoint]
  rw [hu', map_mul, coord_leviComm_mul hy d hhom hd (leviPoint G Z) (leviPoint_mem hZ)
    _ _ i hv k hk, TrivSqZeroExt.snd_add]
  congr 1
  -- The commutator with `u'` in degrees at most `i + 1` is the bracket with its degree-`i + 1`
  -- part `w'`.
  let w' : Fin n → F := fun j => if d j = i + 1 then w j else 0
  have hP : ∀ j, coord (unipotentCorepresentation (Dynamic.Affine.cocharacter ν))
      (leadDual hy d i ((unipotentFunctor (Dynamic.Affine.cocharacter ν)).map
        (dualConstHom _) u')) (y j) = TrivSqZeroExt.inr (TrivSqZeroExt.inl (w' j)) := by
    intro j
    rw [coord_leadDual]
    simp only [w']
    split_ifs with hj
    · rw [coord_map, AlgHom.comp_apply, hcu j hj.le]
      rfl
    · simp only [TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero]
  have hbr := coord_leviComm_bracket hZ hy hd hhom hu w' _ hP k
  rw [coord_leviComm_leadDual hy d hhom hd (leviPoint G Z) (leviPoint_mem hZ) i _ hv k hk]
    at hbr
  rw [TrivSqZeroExt.inr_injective hbr, TrivSqZeroExt.snd_inr]
  have h0 := unipotentLieEquiv_symm_ad_eq_zero hZ hy hd hhom hu (w - w') (i + 1)
    (fun j hj => by
      simp only [Pi.sub_apply, w']
      split_ifs with h
      · exact sub_self _
      · rw [hw j (by omega), sub_zero]) k hk
  have hw' : w = w' + (w - w') := (add_sub_cancel w' w).symm
  rw [hw', unipotentLieEquiv_symm_ad_add hy hu w' (w - w'), Pi.add_apply, h0, add_zero]

end Levi

section Bijection

open UnipotentPushforward

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A continuous triangular map with injective linear part in positive weight coordinates is
a continuous bijection onto the given submodule. -/
theorem chart_bijective {U V : Type u} [TopologicalSpace U]
    [AddCommGroup V] [Module F V] [TopologicalSpace V] (L : Submodule F V)
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (E : (Fin n → F) ≃ₜ U)
    (ℓ : (Fin n → F) ≃L[F] L) (A : Module.End F L) (hA0 : Function.Injective A)
    (N : U → V) (hm : ∀ t, N t ∈ L) (hc : Continuous fun v => ℓ.symm ⟨_, hm (E v)⟩)
    (htri : ∀ y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
      ℓ.symm ⟨_, hm (E (y + w))⟩ k = ℓ.symm ⟨_, hm (E y)⟩ k + ℓ.symm (A (ℓ w)) k)
    (hA : ∀ w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i →
      ℓ.symm (A (ℓ w)) k = 0) :
    Continuous N ∧ Set.BijOn N Set.univ (L : Set V) := by
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace (Fin n → F) := borel _
  have : BorelSpace (Fin n → F) := ⟨rfl⟩
  let Φ := fun v => ℓ.symm ⟨_, hm (E v)⟩
  let B := ℓ.symm.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ ℓ.symm.toLinearEquiv.symm.toLinearMap
  have hinj : Function.Injective B :=
    ℓ.symm.injective.comp (hA0.comp ℓ.symm.symm.injective)
  have hbij : Function.Bijective Φ := by
    refine (unipotentBijection Measure.addHaar (coordFiltration F d) (Finset.univ.sup d)
      ?_ ?_ ?_ B ?_ hinj Φ hc.measurable ?_).1
    · ext v
      simp only [Submodule.mem_top, iff_true, mem_coordFiltration]
      intro j hj
      exact absurd hj (Nat.not_le.2 (hd j))
    · ext v
      simp only [Submodule.mem_bot, mem_coordFiltration]
      refine ⟨fun hv => funext fun j => hv j (Finset.le_sup (Finset.mem_univ j)), ?_⟩
      rintro rfl j _
      rfl
    · intro i i' hii' v hv j hj
      exact hv j (hj.trans hii')
    · exact fun i w hw => hA w i hw
    · intro i y w hw k hk
      change ℓ.symm ⟨_, hm (E (y + w))⟩ k - ℓ.symm ⟨_, hm (E y)⟩ k - ℓ.symm (A (ℓ w)) k = 0
      rw [htri y w i hw k hk]
      ring
  let f : U → L := fun t => ⟨_, hm t⟩
  have he : f = ℓ ∘ Φ ∘ E.symm := by
    funext t
    simp [f, Φ]
  have hfc : Continuous f := by
    rw [he]
    exact ℓ.continuous.comp (hc.comp E.symm.continuous)
  have hfb : Function.Bijective f := by
    rw [he]
    exact ℓ.bijective.comp (hbij.comp E.symm.bijective)
  refine ⟨continuous_subtype_val.comp hfc, fun t _ => hm t, ?_, ?_⟩
  · exact fun _ _ _ _ h => hfb.1 (Subtype.ext h)
  · intro x hx
    obtain ⟨t, ht⟩ := hfb.2 ⟨x, hx⟩
    exact ⟨t, Set.mem_univ _, congrArg Subtype.val ht⟩

attribute [local instance] Langlands.Endoscopy.Weighted.lieSpaceTop

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [Smooth G.X.hom] (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]

/-- **The displacement is a continuous bijection onto `𝔲`.** For a vector `Z` of the Lie
algebra of `Z_G(ν)` such that `ad Z` is injective on `𝔲`, the map `t ↦ Ad(t⁻¹) Z - Z` on the
rational points of `U_G(ν)`, with the subspace topology of `G(F)`, is continuous and maps
`U_G(ν)(F)` bijectively onto `𝔲`. -/
theorem continuous_bijOn_displacement {Z : RationalLie.Space G}
    (hZ : Z ∈ (Dynamic.centralizer ν).lie F)
    (hinj : ∀ x ∈ radical ν, ⁅Z, x⁆ = 0 → x = 0) :
    letI := rationalPointTopology F G.X
    Continuous (fun t : (Dynamic.unipotent ν).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) => (t : rationalPoints G)⁻¹ • Z - Z) ∧
      Set.BijOn (fun t : (Dynamic.unipotent ν).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) => (t : rationalPoints G)⁻¹ • Z - Z)
        Set.univ (radical ν : Set (RationalLie.Space G)) := by
  let := rationalPointTopology F G.X
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates G ν
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have hu : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν := by
    intro N hN
    rw [radical, ← SubgroupFunctor.lie_eq_range _ F (Dynamic.Affine.unipotentHom ν)
      (Dynamic.Affine.isRepresentedBy_unipotentHom ν)] at hN ⊢
    rw [LieAlgebra.ad_apply]
    exact LeviBracketProof.lie_mem_unipotent_lie ν hZ hN
  have hA0 : Function.Injective ((LieAlgebra.ad F _ Z).restrict hu) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact hinj x.val x.property (congrArg Subtype.val hx)
  let E := subgroupCoordinates G ν hy
  let ℓ : (Fin n → F) ≃L[F] radical ν :=
    haveI : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
    continuousEquivOfSubmodule (radical ν) (unipotentLieEquiv G ν hy)
  have hm : ∀ t, (fun t : (Dynamic.unipotent ν).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) => (t : rationalPoints G)⁻¹ • Z - Z) t ∈
        radical ν :=
    fun t => smul_sub_mem_radical hZ hy hd hhom t
  have hsymm : ∀ v, ℓ.symm ⟨_, hm (E v)⟩ = commVector hZ y (E v) := fun v =>
    unipotentLieEquiv_symm_smul_sub hZ hy hd hhom (E v) (hm (E v))
  have hc : Continuous fun v => ℓ.symm ⟨_, hm (E v)⟩ := by
    simp only [hsymm]
    exact continuous_commVector hZ hy
  refine chart_bijective (radical ν) d hd E ℓ _ hA0 _ hm hc ?_ ?_
  · intro v w i hw k hk
    rw [hsymm, hsymm]
    exact commVector_add hZ hy hd hhom hu v w i hw k hk
  · intro w i hw k hk
    exact unipotentLieEquiv_symm_ad_eq_zero hZ hy hd hhom hu w i hw k hk

/-- **The displacement on a representative of `U_G(ν)`.** Let `l : L → G` represent the
centralizer `Z_G(ν)` and `u : U → G` the dynamic unipotent subgroup `U_G(ν)`. For a vector `z`
of the Lie algebra of `L` with image `Z` such that `ad Z` is injective on `𝔲`, the map
`b ↦ Ad(u(b)⁻¹) Z - Z` on `U(F)` with its point topology is continuous and maps `U(F)`
bijectively onto `𝔲`. -/
theorem continuous_bijOn_displacement_of_isRepresentedBy
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l)
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left] (u : U ⟶ G)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u) (z : RationalLie.Space L)
    (hinj : ∀ x ∈ radical ν, ⁅Lie.targetMapLinear l F z, x⁆ = 0 → x = 0) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    Continuous (fun b : rationalPoints U =>
        (rationalPoints.map u b)⁻¹ • Lie.targetMapLinear l F z - Lie.targetMapLinear l F z) ∧
      Set.BijOn (fun b : rationalPoints U =>
        (rationalPoints.map u b)⁻¹ • Lie.targetMapLinear l F z - Lie.targetMapLinear l F z)
        Set.univ (radical ν : Set (RationalLie.Space G)) := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  have hZ : Lie.targetMapLinear l F z ∈ (Dynamic.centralizer ν).lie F := by
    rw [SubgroupFunctor.lie_eq_range _ F l hl]
    exact LinearMap.mem_range_self _ z
  obtain ⟨hc, hb⟩ := continuous_bijOn_displacement ν hZ hinj
  let φ := rationalPointSubgroupHomeomorph F (Dynamic.unipotent ν) u hu
    (Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent ν hu)
  have h : (fun b : rationalPoints U =>
      (rationalPoints.map u b)⁻¹ • Lie.targetMapLinear l F z - Lie.targetMapLinear l F z) =
        (fun t : (Dynamic.unipotent ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) =>
          (t : rationalPoints G)⁻¹ • Lie.targetMapLinear l F z - Lie.targetMapLinear l F z) ∘
          φ := by
    funext b
    rfl
  rw [h]
  exact ⟨hc.comp φ.continuous, hb.comp (φ.bijective.bijOn_univ)⟩

end Bijection

end Langlands.Endoscopy.Weighted.RationalDisplacement
