import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Dynamic.UnipotentPolynomialCoordinates
import Langlands.GroupScheme.Dynamic.UnipotentPrimitiveCoordinate
import Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates
import Langlands.GroupScheme.Dynamic.UnipotentLeviCommutator
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Lie.PolynomialKernelCoordinates
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.PointTopology
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Polynomial coordinates on the rational points of a dynamic unipotent subgroup

For a cocharacter `χ` of an affine group `G` over a field `k`, this module reads points of `G`
in its corepresented model through `GradedCoordinates.modelPoint`. It constructs the following
coordinates and isomorphisms.

* homogeneous polynomial coordinates `y` of positive weights on the dynamic unipotent subgroup
  `U_G(χ)` when `G` is smooth (`exists_coordinates`).
* the group isomorphism `subgroupMulEquiv` between the `k`-points of the corepresented dynamic
  unipotent group and the rational points of `U_G(χ)`.
* the coordinate bijection `pointEquiv : U_G(χ)(k) ≃ kⁿ`, continuous for the point topology
  for any topology on `k`. When `k` is a topological ring, its inverse defines the
  homeomorphism `subgroupCoordinates : kⁿ ≃ₜ U_G(χ)(k)`.
* linear coordinates `unipotentLieEquiv : kⁿ ≃ₗ[k] 𝔲` on the image `𝔲` of the Lie algebra of
  `U_G(χ)` in that of `G`, compatible with `y` (`modelPoint_unipotentLieEquiv`,
  `coord_lieKernelPoint`).

It is the field-level counterpart of `IntegralModel.DynamicUnipotentCoordinates` and
`IntegralModel.DynamicUnipotentTransport`, with the corepresented model of `G` in place of an
integral model. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic.RationalCoordinates

open Corepresented Corepresented.UnipotentPrimitive GradedCoordinates
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
  (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

/-- The coordinate algebra `B ⧸ J` of the dynamic unipotent subgroup `U_G(χ)` in the
corepresented coordinates of `G`. -/
abbrev coordAlgebra : CommAlgCat.{u} (CommRingCat.of k) :=
  quotientAlgebra (unipotentIdeal (Affine.cocharacter χ))

/-- Membership of a point in `U_G(χ)`, read in the corepresented model. -/
theorem modelPoint_mem_unipotent_iff {A : CommAlgCat.{u} (CommRingCat.of k)}
    (x : G.affinePoints A) :
    modelPoint G A x ∈ affineSubgroups (F := AffineCoordinates.functor G)
      (e := AffineCoordinates.corepresentation G) (Dynamic.unipotent (Affine.cocharacter χ)) A ↔
      x ∈ (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of k)).obj (op A)) := by
  rw [unipotent_eq_comap_of_iso χ (AffineCoordinates.groupSchemeIso G).symm]
  change (affinePointsEquiv (AffineCoordinates.functor G) (AffineCoordinates.corepresentation G)
    A).symm (modelPoint G A x) ∈ (Dynamic.unipotent (Affine.cocharacter χ)).carrier _ ↔ _
  rw [modelPoint_apply, MulEquiv.symm_apply_apply]
  rfl

/-- Membership of a point in the centralizer `Z_G(χ)`, read in the corepresented model. -/
theorem modelPoint_mem_centralizer_iff {A : CommAlgCat.{u} (CommRingCat.of k)}
    (x : G.affinePoints A) :
    modelPoint G A x ∈ affineSubgroups (F := AffineCoordinates.functor G)
      (e := AffineCoordinates.corepresentation G) (Dynamic.centralizer (Affine.cocharacter χ)) A ↔
      x ∈ (Dynamic.centralizer χ).carrier ((algSpec (CommRingCat.of k)).obj (op A)) := by
  rw [centralizer_eq_comap_of_iso χ (AffineCoordinates.groupSchemeIso G).symm]
  change (affinePointsEquiv (AffineCoordinates.functor G) (AffineCoordinates.corepresentation G)
    A).symm (modelPoint G A x) ∈ (Dynamic.centralizer (Affine.cocharacter χ)).carrier _ ↔ _
  rw [modelPoint_apply, MulEquiv.symm_apply_apply]
  rfl

section Smooth

variable [Smooth G.X.hom]

/-- The coordinate algebra of a smooth affine group over a field is smooth. -/
theorem smooth_coordinates :
    Algebra.Smooth (CommRingCat.of k) (AffineCoordinates.algebra G) :=
  (DynamicSmooth.smooth_algSpec_iff (AffineCoordinates.algebra G)).1
    (smooth_of_over_iso ((Grp.forget _).mapIso (AffineCoordinates.groupSchemeIso G))
      (inferInstance : Smooth G.X.hom))

/-- Homogeneous polynomial coordinates of positive degrees on `U_G(χ)` exist. -/
theorem exists_coordinates :
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → coordAlgebra G χ), (∀ i, 0 < d i) ∧
      (∀ i, y i ∈ CommutativeAlgebra.GradedLine.homog
        (isGrading_unipCoaction (Affine.cocharacter χ)) (d i)) ∧
      Function.Bijective (MvPolynomial.aeval y :
        MvPolynomial (Fin n) (CommRingCat.of k) →ₐ[CommRingCat.of k] coordAlgebra G χ) := by
  have := smooth_coordinates G
  have : IsDomain (CommRingCat.of k) := inferInstanceAs (IsDomain k)
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocalRing (CommRingCat.of k) := inferInstanceAs (IsLocalRing k)
  exact exists_homogeneous_unipotent_coordinates (Affine.cocharacter χ)

end Smooth

section Points

/-- Rational points of `G` as points of its corepresented model with coefficients in `k`. -/
def baseMulEquiv : rationalPoints G ≃* (AffineCoordinates.functor G).obj (baseTest k) where
  toFun p := modelPoint G (baseTest k) (toBase (baseTest k) ≫ p)
  invFun q := (rationalPointEquiv k G.X).symm ((modelPointEquiv G (baseTest k)).symm q)
  left_inv p := by
    simp only
    rw [← rationalPointEquiv_eq_toBase, ← modelPointEquiv_apply, MulEquiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  right_inv q := by
    simp only
    rw [← rationalPointEquiv_eq_toBase, Equiv.apply_symm_apply, modelPoint_modelPointEquiv_symm]
  map_mul' p q := by
    simp only
    rw [MonObj.comp_mul, map_mul]

theorem baseMulEquiv_apply (p : rationalPoints G) :
    baseMulEquiv G p = modelPoint G (baseTest k) (toBase (baseTest k) ≫ p) := rfl

/-- A rational point lies in `U_G(χ)` exactly when its model point does. -/
theorem baseMulEquiv_mem_iff (p : rationalPoints G) :
    baseMulEquiv G p ∈ affineSubgroups (Dynamic.unipotent (Affine.cocharacter χ)) (baseTest k) ↔
      p ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
  rw [baseMulEquiv_apply, modelPoint_mem_unipotent_iff]
  constructor
  · intro h
    have h' := SubgroupFunctor.comp_mem _ (fromBase k) h
    rwa [← Category.assoc, fromBase_toBase, Category.id_comp] at h'
  · exact SubgroupFunctor.comp_mem _ _

/-- **The group `U_G(χ)(k)` as points of the model.** The rational points of the dynamic
unipotent subgroup functor are, as a group, the `k`-valued points of the corepresented dynamic
unipotent group. -/
def subgroupMulEquiv :
    (unipotentFunctor (Affine.cocharacter χ)).obj (baseTest k) ≃*
      (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) where
  toFun q := ⟨(baseMulEquiv G).symm q.1, (baseMulEquiv_mem_iff G χ _).1 (by
    rw [MulEquiv.apply_symm_apply]
    exact q.2)⟩
  invFun p := ⟨baseMulEquiv G p.1, (baseMulEquiv_mem_iff G χ p.1).2 p.2⟩
  left_inv q := Subtype.ext ((baseMulEquiv G).apply_symm_apply q.1)
  right_inv p := Subtype.ext ((baseMulEquiv G).symm_apply_apply p.1)
  map_mul' q q' := Subtype.ext ((baseMulEquiv G).symm.map_mul q.1 q'.1)

theorem subgroupMulEquiv_symm_apply_val
    (p : (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
    ((subgroupMulEquiv G χ).symm p).val = modelPoint G (baseTest k) (toBase (baseTest k) ≫ p.1) :=
  rfl

variable {n : ℕ} {y : Fin n → coordAlgebra G χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of k) →ₐ[CommRingCat.of k] coordAlgebra G χ))

include hy in
/-- Points of the corepresented dynamic unipotent group with the same `y`-coordinates agree. -/
theorem unipotent_ext {A : CommAlgCat.{u} (CommRingCat.of k)}
    {p q : (unipotentFunctor (Affine.cocharacter χ)).obj A}
    (h : ∀ j, coord (unipotentCorepresentation (Affine.cocharacter χ)) p (y j) =
      coord (unipotentCorepresentation (Affine.cocharacter χ)) q (y j)) :
    p = q :=
  coord_injective _ (algHom_ext_of_aeval_surjective (Affine.cocharacter χ) hy.2 h)

variable (y) in
/-- The `y`-coordinates of a rational point of `U_G(χ)`. -/
def pointCoord (p : (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
    (j : Fin n) : k :=
  coord (unipotentCorepresentation (Affine.cocharacter χ)) ((subgroupMulEquiv G χ).symm p) (y j)

/-- The point of the corepresented dynamic unipotent group with prescribed `y`-coordinates. -/
def coordPoint (v : Fin n → k) : (unipotentFunctor (Affine.cocharacter χ)).obj (baseTest k) :=
  ofCoord (unipotentCorepresentation (Affine.cocharacter χ))
    ((MvPolynomial.aeval v).comp (AlgEquiv.ofBijective (MvPolynomial.aeval y) hy).symm.toAlgHom)

theorem coord_coordPoint_apply (v : Fin n → k) (b : coordAlgebra G χ) :
    coord (unipotentCorepresentation (Affine.cocharacter χ)) (coordPoint G χ hy v) b =
      MvPolynomial.aeval v ((AlgEquiv.ofBijective (MvPolynomial.aeval y) hy).symm b) := by
  rw [coordPoint, coord_ofCoord]
  rfl

theorem coord_coordPoint (v : Fin n → k) (j : Fin n) :
    coord (unipotentCorepresentation (Affine.cocharacter χ)) (coordPoint G χ hy v) (y j) = v j := by
  rw [coord_coordPoint_apply]
  have : (AlgEquiv.ofBijective (MvPolynomial.aeval y) hy).symm (y j) = MvPolynomial.X j := by
    apply (AlgEquiv.ofBijective (MvPolynomial.aeval y) hy).injective
    rw [AlgEquiv.apply_symm_apply]
    exact (MvPolynomial.aeval_X y j).symm
  rw [this, MvPolynomial.aeval_X]

/-- The rational points of `U_G(χ)` in the polynomial coordinates `y`. -/
def pointEquiv :
    (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≃ (Fin n → k) where
  toFun := pointCoord G χ y
  invFun v := subgroupMulEquiv G χ (coordPoint G χ hy v)
  left_inv p := by
    simp only
    rw [← (subgroupMulEquiv G χ).apply_symm_apply p]
    congr 1
    refine unipotent_ext G χ hy fun j => ?_
    rw [coord_coordPoint, pointCoord, MulEquiv.symm_apply_apply]
  right_inv v := by
    funext j
    simp only
    rw [pointCoord, MulEquiv.symm_apply_apply, coord_coordPoint]

theorem pointEquiv_apply
    (p : (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))) (j : Fin n) :
    pointEquiv G χ hy p j =
      coord (unipotentCorepresentation (Affine.cocharacter χ)) ((subgroupMulEquiv G χ).symm p)
        (y j) := rfl

theorem pointEquiv_symm_apply (v : Fin n → k) :
    (pointEquiv G χ hy).symm v = subgroupMulEquiv G χ (coordPoint G χ hy v) := rfl

section Topology

variable [TopologicalSpace k] [IsTopologicalRing k]

omit [IsTopologicalRing k] in
/-- The coordinates are continuous for the rational point topology. -/
theorem continuous_pointEquiv :
    letI := rationalPointTopology k G.X
    Continuous (pointEquiv G χ hy) := by
  let _ := rationalPointTopology k G.X
  let _ := G.affinePointsTopologicalSpace (baseTest k)
  refine continuous_pi fun j => ?_
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y j)
  have h : (fun p => pointEquiv G χ hy p j) = fun p =>
      coord (AffineCoordinates.corepresentation G)
        (modelPoint G (baseTest k) (toBase (baseTest k) ≫ p.1)) b := by
    funext p
    rw [pointEquiv_apply, ← hb]
    rfl
  rw [h]
  exact (continuous_coord_modelPoint G (baseTest k) b).comp
    ((continuous_toBase_comp G).comp continuous_subtype_val)

/-- When `k` is a topological ring, the inverse of the coordinates is continuous for the
rational point topology. -/
theorem continuous_pointEquiv_symm :
    letI := rationalPointTopology k G.X
    Continuous (pointEquiv G χ hy).symm := by
  let _ := rationalPointTopology k G.X
  let _ := G.affinePointsTopologicalSpace (baseTest k)
  refine Continuous.subtype_mk ?_ _
  change Continuous fun v => (rationalPointEquiv k G.X).symm
    ((modelPointEquiv G (baseTest k)).symm (coordPoint G χ hy v).1)
  refine (rationalPointsAffineHomeomorph G).symm.continuous.comp
    (f := fun v => (modelPointEquiv G (baseTest k)).symm (coordPoint G χ hy v).1) ?_
  refine continuous_modelPointEquiv_symm G (baseTest k) fun b => ?_
  have h : (fun v : Fin n → k => coord (AffineCoordinates.corepresentation G)
      (coordPoint G χ hy v).1 b) = fun v =>
        MvPolynomial.eval v ((AlgEquiv.ofBijective (MvPolynomial.aeval y) hy).symm
          (Ideal.Quotient.mk _ b)) := by
    funext v
    rw [coord_val, coord_coordPoint_apply]
    rfl
  rw [h]
  exact MvPolynomial.continuous_eval _

/-- **Polynomial coordinates on `U_G(χ)(k)`.** When `k` is a topological ring, the rational
points of the dynamic unipotent subgroup functor in `G(k)`, with the subspace topology, are
homeomorphic to `kⁿ` through the polynomial coordinates `y`. -/
def subgroupCoordinates :
    letI := rationalPointTopology k G.X
    (Fin n → k) ≃ₜ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
  letI := rationalPointTopology k G.X
  { toEquiv := (pointEquiv G χ hy).symm
    continuous_toFun := continuous_pointEquiv_symm G χ hy
    continuous_invFun := continuous_pointEquiv G χ hy }

theorem subgroupCoordinates_symm_apply
    (p : (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))) (j : Fin n) :
    letI := rationalPointTopology k G.X
    (subgroupCoordinates G χ hy).symm p j =
      coord (unipotentCorepresentation (Affine.cocharacter χ)) ((subgroupMulEquiv G χ).symm p)
        (y j) := rfl

end Topology

end Points

section LieCoordinates

/-- The corepresented dynamic unipotent group is affine over the base. -/
theorem isAffineHom_unipotentGroup :
    IsAffineHom (Corepresented.groupScheme (unipotentFunctor (Affine.cocharacter χ))
      (unipotentCorepresentation (Affine.cocharacter χ))).X.hom := by
  change IsAffineHom ((algSpec _).obj (op _)).hom
  rw [algSpec_obj_hom]
  exact isAffineHom_of_isAffine (X := Spec (CommRingCat.of (Corepresented.quotientAlgebra
    (Corepresented.unipotentIdeal (Affine.cocharacter χ))))) _

attribute [local instance] isAffineHom_unipotentGroup

variable {n : ℕ} {y : Fin n → coordAlgebra G χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of k) →ₐ[CommRingCat.of k] coordAlgebra G χ))

/-- The Lie algebra of `U_G(χ)` in the coordinates `y`: the infinitesimal parts of `y` at a
point of the Lie kernel. -/
abbrev lieCoordEquiv : Additive (lieKernel (Affine.unipotentScheme χ) k) ≃ₗ[k] (Fin n → k) :=
  lieKernelCoordEquiv (unipotentCorepresentation (Affine.cocharacter χ)) k hy

/-- The Lie algebra of `U_G(χ)` with linear coordinates `y`. -/
def lieSpaceEquiv : (Fin n → k) ≃ₗ[k] Additive (lieKernel (Affine.unipotentScheme χ) k) :=
  (lieCoordEquiv G χ hy).symm

/-- The differential of the inclusion `U_G(χ) → G` is injective. -/
theorem targetMapLinear_unipotentHom_injective :
    Function.Injective (Lie.targetMapLinear (Affine.unipotentHom χ) k) := by
  have hc := Affine.isClosedSubgroup_unipotentHom χ
  let : Mono (Affine.unipotentHom χ).hom.hom := hc.mono_overHom
  exact Lie.targetMapLinear_injective _ k

variable [IsAffineHom G.X.hom]

/-- **Linear coordinates on `𝔲`.** The image of the differential of `U_G(χ) → G` is identified
with `kⁿ` through the infinitesimal parts of the polynomial coordinates `y`. -/
def unipotentLieEquiv :
    (Fin n → k) ≃ₗ[k] LinearMap.range (Lie.targetMapLinear (Affine.unipotentHom χ) k) :=
  (lieSpaceEquiv G χ hy).trans
    (LinearEquiv.ofInjective _ (targetMapLinear_unipotentHom_injective G χ))

theorem unipotentLieEquiv_apply_coe (v : Fin n → k) :
    (unipotentLieEquiv G χ hy v : Additive (lieKernel G k)) =
      Lie.targetMapLinear (Affine.unipotentHom χ) k (lieSpaceEquiv G χ hy v) := rfl

omit [IsAffineHom G.X.hom] in
/-- The model point of a point of `U_G(χ)` is the point of the corepresented dynamic unipotent
group given by its own corepresented coordinates. -/
theorem modelPoint_comp_unipotentHom {A : CommAlgCat.{u} (CommRingCat.of k)}
    (w : (algSpec (CommRingCat.of k)).obj (op A) ⟶ (Affine.unipotentScheme χ).X) :
    modelPoint G A (w ≫ (Affine.unipotentHom χ).hom.hom) =
      (affinePointsEquiv (unipotentFunctor (Affine.cocharacter χ))
        (unipotentCorepresentation (Affine.cocharacter χ)) A w).val := by
  rw [modelPoint_apply]
  change affinePointsEquiv (AffineCoordinates.functor G) (AffineCoordinates.corepresentation G) A
    ((w ≫ (Corepresented.cutHom _ ≫ (AffineCoordinates.groupSchemeIso G).hom).hom.hom) ≫
      (AffineCoordinates.groupSchemeIso G).inv.hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc, Dynamic.comp_hom_hom_comp_inv_hom]
  exact Corepresented.groupSchemeMap_affinePoints _ _ (Corepresented.cutInclusion _) w

/-- The vector of `𝔲` with linear coordinates `v` is, in the model, the point of the
corepresented dynamic unipotent group over the dual numbers given by the Lie kernel point with
coordinates `v`. -/
theorem modelPoint_unipotentLieEquiv (v : Fin n → k) :
    modelPoint G (dualTest k)
        (Additive.toMul (unipotentLieEquiv G χ hy v : Additive (lieKernel G k))).val =
      (lieKernelPoint (unipotentCorepresentation (Affine.cocharacter χ)) k
        ((lieCoordEquiv G χ hy).symm v)).val := by
  have h1 : (Additive.toMul (unipotentLieEquiv G χ hy v : Additive (lieKernel G k))).val =
      (Additive.toMul (lieSpaceEquiv G χ hy v)).val ≫ (Affine.unipotentHom χ).hom.hom := rfl
  rw [h1, modelPoint_comp_unipotentHom]
  rfl

omit [IsAffineHom G.X.hom] in
/-- The `y`-coordinates of the point of the corepresented dynamic unipotent group given by a
Lie kernel point are `ε` times its linear coordinates. -/
theorem coord_lieKernelPoint (d : Fin n → ℕ) (hd : ∀ j, 0 < d j)
    (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
      (isGrading_unipCoaction (Affine.cocharacter χ)) (d j))
    (X : Additive (lieKernel (Affine.unipotentScheme χ) k)) (j : Fin n) :
    coord (unipotentCorepresentation (Affine.cocharacter χ))
        (lieKernelPoint (unipotentCorepresentation (Affine.cocharacter χ)) k X) (y j) =
      TrivSqZeroExt.inr (lieCoordEquiv G χ hy X j) := by
  apply TrivSqZeroExt.ext
  · rw [fst_coord_lieKernelPoint]
    exact coord_one_y d hhom hd j
  · rfl

end LieCoordinates

end Langlands.GroupScheme.Dynamic.RationalCoordinates
