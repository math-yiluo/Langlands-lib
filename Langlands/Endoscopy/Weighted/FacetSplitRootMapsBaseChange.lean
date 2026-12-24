import Langlands.Endoscopy.Weighted.FacetSplitRootMaps
import Langlands.GroupScheme.Rational.SteinbergRootFieldBaseChange
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Rational.RootActionWeights

/-! # Scalar extension of Kostant root maps

The scalar extension of a family of Kostant root maps along an algebraic field
extension is a family of Kostant root maps of the extended pinning, with the
same coefficients. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "bc" => algebraBaseMap k F
local notation "GF" => Functor.obj (GroupScheme.baseChange bc) G

local instance splitRootMapsBaseChangeAffine : IsAffineHom (GF).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom bc)
  infer_instance

local instance splitRootMapsStandardAffine (K : Type u) [Field K] :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

local instance splitRootMapsStandardBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange bc).obj
      (VectorGroup.groupScheme (CommRingCat.of k) 1)).X.hom := by
  change IsAffineHom (pullback.snd _ bc)
  infer_instance

local instance splitRootMapsStandardFiniteType :
    LocallyOfFiniteType (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom := by
  have := RelativeRoot.IsVectorGroupOfDimension.smooth
    ⟨VectorGroup.coordinates (CommRingCat.of k) 1, VectorGroup.isNaturalVectorCoordinates⟩
  infer_instance

namespace RootMapBaseChange

/-- A point of the standard line is the scalar point of its coordinate. -/
theorem eq_scalarPoint_crd {K : Type u} [Field K] {Z : Over (Spec (CommRingCat.of K))}
    (A : Z ⟶ (VectorGroup.groupScheme (CommRingCat.of K) 1).X) :
    A = VectorGroup.scalarPoint (CommRingCat.of K) Z (RootCell.crd A) := by
  apply VectorGroup.points_ext
  intro j
  rw [Subsingleton.elim j 0, VectorGroup.coordinates_scalarPoint]

/-- The scalar extension of a one-parameter additive map, with its source
identified with the standard line over the extension. -/
def extend (u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G) :
    VectorGroup.groupScheme (CommRingCat.of F) 1 ⟶ GF :=
  (VectorGroup.fieldBaseChangeIso k F 1).inv ≫ (GroupScheme.baseChange bc).map u

omit [IsAffineHom G.X.hom] in
/-- Evaluation of the extended map corresponds to evaluation of the original map
at the same scalar. -/
theorem extend_point (u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G)
    (T : Over (Spec (CommRingCat.of F))) (c : Γ(T.left, ⊤)) :
    baseChangePointsEquiv bc G T
        (VectorGroup.scalarPoint (CommRingCat.of F) T c ≫ (extend u).hom.hom) =
      VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj T) c ≫ u.hom.hom := by
  rw [extend, Grp.comp_hom_hom, ← Category.assoc, baseChangePointsEquiv_comp,
    VectorGroup.baseChangePointsEquiv_scalarPoint_inv]

omit [IsAffineHom G.X.hom] in
/-- Evaluation of the extended map at any point of the standard line. -/
theorem extend_comp (u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G)
    {T : Over (Spec (CommRingCat.of F))}
    (X : T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X) :
    baseChangePointsEquiv bc G T (X ≫ (extend u).hom.hom) =
      VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj T) (RootCell.crd (k := F) X) ≫
        u.hom.hom := by
  conv_lhs => rw [eq_scalarPoint_crd X]
  exact extend_point u T _

omit [IsAffineHom G.X.hom] in
/-- Torus equivariance persists under scalar extension. -/
theorem extend_isTorusEquivariant {T₀ : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T₀.toGrp ⟶ G} {u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G}
    {α : characterLattice T₀} (h : VectorGroup.IsTorusEquivariant i u α) :
    VectorGroup.IsTorusEquivariant (T := (CommGroupScheme.baseChange bc).obj T₀)
      ((GroupScheme.baseChange bc).map i) (extend (F := F) u)
      (characterLattice.baseChange bc T₀ α) := by
  intro T t c
  apply (baseChangePointsEquiv bc G T).injective
  rw [map_mul, map_mul, map_inv, extend_point, extend_point, baseChangePointsEquiv_comp]
  rw [show VectorGroup.charValue (characterLattice.baseChange bc T₀ α) T t =
      VectorGroup.charValue α ((Over.map bc).obj T) (baseChangePointsEquiv bc T₀.toGrp T t) by
    exact congrArg Units.val (RelativeRoot.characterValue_baseChange bc α T t)]
  exact h ((Over.map bc).obj T) (baseChangePointsEquiv bc T₀.toGrp T t) c

omit [IsAffineHom G.X.hom] in
/-- A cocharacter point of the extended torus projects to the same cocharacter
point of the original torus. -/
theorem extend_cocharacter {T₀ : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T₀.toGrp ⟶ G) (ν : cocharacterLattice T₀) (Z : Over (Spec (CommRingCat.of F)))
    (v : Γ(Z.left, ⊤)ˣ) :
    baseChangePointsEquiv bc G Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (cocharacterLattice.baseChange bc T₀ ν)).hom.hom ≫
        ((GroupScheme.baseChange bc).map i).hom.hom) =
      (Gm.pointsEquiv _ ((Over.map bc).obj Z)).symm v ≫
        (CommGroupScheme.groupHom ν).hom.hom ≫ i.hom.hom := by
  rw [← Category.assoc, baseChangePointsEquiv_comp, cocharacterLattice.baseChange_points,
    MulEquiv.apply_symm_apply, Category.assoc]

/-- The coordinate of a scalar point over the restricted test scheme. -/
theorem crd_scalarPoint (Z : Over (Spec (CommRingCat.of F))) (c : Γ(Z.left, ⊤)) :
    RootCell.crd (VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj Z) c) = c := by
  rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]

omit [IsAffineHom G.X.hom] in
/-- The rank-one relation persists under scalar extension. -/
theorem extend_relation {T₀ : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T₀.toGrp ⟶ G} {ν : cocharacterLattice T₀}
    {xp xm : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G}
    (h : ∀ Z, RootCell.RelationOver i ν xp xm Z) (Z : Over (Spec (CommRingCat.of F))) :
    RootCell.RelationOver (T := (CommGroupScheme.baseChange bc).obj T₀)
      ((GroupScheme.baseChange bc).map i) (cocharacterLattice.baseChange bc T₀ ν)
      (extend xp) (extend xm) Z := by
  intro A B A' B' v hv hA hB
  have h' := h ((Over.map bc).obj Z)
    (VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj Z) (RootCell.crd (k := F) A))
    (VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj Z) (RootCell.crd (k := F) B))
    (VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj Z) (RootCell.crd (k := F) A'))
    (VectorGroup.scalarPoint (CommRingCat.of k) ((Over.map bc).obj Z) (RootCell.crd (k := F) B'))
    v (by rw [crd_scalarPoint, crd_scalarPoint]; exact hv)
    (by rw [crd_scalarPoint, crd_scalarPoint]; exact hA)
    (by rw [crd_scalarPoint, crd_scalarPoint]; exact hB)
  rw [RootCell.RelationAt] at h' ⊢
  apply (baseChangePointsEquiv bc G Z).injective
  rw [map_mul, map_mul, map_mul, extend_comp, extend_comp, extend_comp, extend_comp,
    extend_cocharacter]
  exact h'

set_option synthInstance.maxHeartbeats 100000 in
/-- The differential of the extended map is the scalar extension of the
original differential. -/
theorem extend_derivative [LocallyOfFiniteType G.X.hom]
    (u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G) :
    Lie.targetMapLinear (extend (F := F) u) F (VectorGroup.standardEpsilon F) =
      Lie.schemeScalarExtension (K := F) G
        (1 ⊗ₜ[k] Lie.targetMapLinear u k (VectorGroup.standardEpsilon k)) := by
  rw [← VectorGroup.targetMapLinear_fieldBaseChangeIso_standardEpsilon k F,
    ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp]
  have hcomp : (VectorGroup.fieldBaseChangeIso k F 1).hom ≫ extend (F := F) u =
      (GroupScheme.baseChange bc).map u := by
    rw [extend, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [hcomp, Lie.targetMapLinear_schemeScalarExtension_one_tmul]

end RootMapBaseChange

namespace KostantRootMaps

variable {p : SplitPinning G} {c : p.base.support → ℤ}

set_option synthInstance.maxHeartbeats 200000 in
/-- Scalar extension of Kostant root maps along an algebraic field extension. -/
def fieldBaseChange [Algebra.IsAlgebraic k F] (r : KostantRootMaps p c) :
    KostantRootMaps (p.baseChange (F := F))
      (fun a => c ((p.baseChangeSimpleEquiv (F := F)).symm a)) where
  pos a := RootMapBaseChange.extend (r.pos ((p.baseChangeSimpleEquiv (F := F)).symm a))
  neg a := RootMapBaseChange.extend (r.neg ((p.baseChangeSimpleEquiv (F := F)).symm a))
  pos_weight a := RootMapBaseChange.extend_isTorusEquivariant (F := F)
    (r.pos_weight ((p.baseChangeSimpleEquiv (F := F)).symm a))
  neg_weight a := by
    have h := RootMapBaseChange.extend_isTorusEquivariant (F := F)
      (r.neg_weight ((p.baseChangeSimpleEquiv (F := F)).symm a))
    rw [map_neg] at h
    exact h
  relation a Z := RootMapBaseChange.extend_relation (F := F)
    (r.relation ((p.baseChangeSimpleEquiv (F := F)).symm a)) Z
  tangent a := by
    have := p.isConnectedReductive.smooth
    obtain ⟨a₀, rfl⟩ := (p.baseChangeSimpleEquiv (F := F)).surjective a
    rw [Equiv.symm_apply_apply, p.baseChange_rootVector, ← r.tangent a₀,
      Facet.gaEpsilon_eq_standardEpsilon, Facet.gaEpsilon_eq_standardEpsilon,
      RootMapBaseChange.extend_derivative]
    rw [Int.cast_smul_eq_zsmul F, Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, map_zsmul]

end KostantRootMaps


namespace RootMapBaseChange

/-- The coordinate of the evaluation of the standard line at a scalar. -/
theorem crd_affinePoint {K : Type u} [Field K] (A : CommAlgCat.{u} K) (t : A) :
    RootCell.crd (VectorGroup.affinePoint (R := CommRingCat.of K) (d := 1) A (fun _ => t)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv t := by
  rw [VectorGroup.affinePoint_eq_scalarPoint, RootCell.crd, VectorGroup.coordinates_scalarPoint]

omit [IsAffineHom G.X.hom] in
/-- Evaluation of the extended map at a scalar of the small field is the scalar
extension of the evaluation of the original map. -/
theorem affineBaseChangeEquiv_simpleRootPoint
    (u : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ G) (t : k) :
    Lie.affineBaseChangeEquiv k F G F (simpleRootPoint (extend (F := F) u) (algebraMap k F t)) =
      Lie.affineMap G (Algebra.ofId k F) (simpleRootPoint u t) := by
  have h1 : Lie.affineBaseChangeEquiv k F G F
      (simpleRootPoint (extend (F := F) u) (algebraMap k F t)) =
      (Lie.affineBaseTestIso k F F).inv ≫ baseChangePointsEquiv bc G _
        (VectorGroup.affinePoint (R := CommRingCat.of F) (d := 1) (CommAlgCat.of F F)
          (fun _ => algebraMap k F t) ≫ (extend u).hom.hom) := rfl
  rw [h1, extend_comp, Lie.affineMap_apply, simpleRootPoint, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [eq_scalarPoint_crd ((Lie.affineBaseTestIso k F F).inv ≫ _),
    eq_scalarPoint_crd ((algSpec (CommRingCat.of k)).map _ ≫ _)]
  congr 1
  rw [RootCell.crd_comp, RootCell.crd_comp, crd_scalarPoint, crd_affinePoint, crd_affinePoint]
  change (Scheme.ΓSpecIso (CommRingCat.of F)).inv (algebraMap k F t) =
    (Spec.map (CommRingCat.ofHom (algebraMap k F))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv t)
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

end RootMapBaseChange

namespace KostantRootMaps

variable {p : SplitPinning G} {c : p.base.support → ℤ}

/-- The simple lift of the extended root maps at the extended simple root is the
scalar extension of the original simple lift. -/
theorem affineBaseChangeEquiv_simpleLift [Algebra.IsAlgebraic k F]
    (r : KostantRootMaps p c) (a : p.base.support) :
    Lie.affineBaseChangeEquiv k F G F
        ((r.fieldBaseChange (F := F)).simpleLift (p.baseChangeSimpleEquiv (F := F) a)) =
      Lie.affineMap G (Algebra.ofId k F) (r.simpleLift a) := by
  simp only [simpleLift, map_mul]
  change Lie.affineBaseChangeEquiv k F G F
        (simpleRootPoint (RootMapBaseChange.extend
          (r.pos ((p.baseChangeSimpleEquiv (F := F)).symm (p.baseChangeSimpleEquiv a)))) 1) *
      Lie.affineBaseChangeEquiv k F G F
        (simpleRootPoint (RootMapBaseChange.extend
          (r.neg ((p.baseChangeSimpleEquiv (F := F)).symm (p.baseChangeSimpleEquiv a)))) (-1)) *
      Lie.affineBaseChangeEquiv k F G F
        (simpleRootPoint (RootMapBaseChange.extend
          (r.pos ((p.baseChangeSimpleEquiv (F := F)).symm (p.baseChangeSimpleEquiv a)))) 1) = _
  rw [Equiv.symm_apply_apply, ← map_one (algebraMap k F), ← map_neg (algebraMap k F),
    RootMapBaseChange.affineBaseChangeEquiv_simpleRootPoint,
    RootMapBaseChange.affineBaseChangeEquiv_simpleRootPoint]

end KostantRootMaps

end Langlands.Endoscopy.Weighted
