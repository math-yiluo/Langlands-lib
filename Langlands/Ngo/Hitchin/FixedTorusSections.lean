import Langlands.Ngo.Hitchin.ComponentFixedNorm
import Langlands.Ngo.Hitchin.GroupPowers
import WeilConjectures.AlgebraicGeometry.Proper.Smooth.ProperSmoothCurvesGaHigherDirectImageDegreeZero
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Sections of the normalized fixed torus

Over the curve family of a test scheme, the sections of the fixed group of the induced action
on a power of restricted units are the points of the fixed torus over the field
(Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 4.8.1 and the Galois
description before Lemma 4.8.4). If the fixed torus is finite and unramified, these sections
form a finite étale group scheme. -/

noncomputable section
universe u v w d e t
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
namespace PowerCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {J K : CommGroupScheme S} {I : Type v} [Fintype I]
  (D : PowerCoordinates J K I)

/-- Composition with a homomorphism, as a homomorphism of groups of points. -/
def postcomp {G H : CommGroupScheme S} (f : G ⟶ H) (W : Over S) : (W ⟶ G.X) →* (W ⟶ H.X) where
  toFun x := x ≫ (CommGroupScheme.groupHom f).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

@[simp] theorem postcomp_apply {G H : CommGroupScheme S} (f : G ⟶ H) (W : Over S) (x : W ⟶ G.X) :
    postcomp f W x = x ≫ (CommGroupScheme.groupHom f).hom.hom := rfl

/-- The points of a power are the families of their coordinates. -/
def pointsEquiv (W : Over S) : (W ⟶ K.X) ≃* (I → (W ⟶ J.X)) where
  toFun x i := x ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom
  invFun y := ∏ i, y i ≫ (CommGroupScheme.groupHom (D.single i)).hom.hom
  left_inv x := by
    have h := comp_groupHom_sum x Finset.univ (fun i => D.proj i ≫ D.single i)
    rw [D.total] at h
    simp only [comp_groupHom_comp] at h
    exact h.symm
  right_inv y := by
    funext j
    change postcomp (D.proj j) W (∏ i, y i ≫ (CommGroupScheme.groupHom (D.single i)).hom.hom) = y j
    rw [map_prod, Finset.prod_eq_single j]
    · rw [postcomp_apply, ← comp_groupHom_comp, D.diag]
      exact Category.comp_id (y j)
    · intro i _ h
      rw [postcomp_apply, ← comp_groupHom_comp, D.offDiag i j h,
        comp_groupHom_zero]
    · simp
  map_mul' x y := funext fun i => MonObj.mul_comp x y _

@[simp] theorem pointsEquiv_apply (W : Over S) (x : W ⟶ K.X) (i : I) :
    D.pointsEquiv W x i = x ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom := rfl

section Matrices
variable {N : Type w} [AddCommGroup N] (b : Module.Basis I ℤ N)

theorem matrix_proj (L : N →ₗ[ℤ] N) (e : J ⟶ J) (j : I) :
    D.matrix b L e ≫ D.proj j = ∑ i, b.repr (L (b i)) j • (D.proj i ≫ e) := by
  rw [matrix, assemble, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Category.assoc, column_proj, Preadditive.comp_zsmul, Category.comp_id]

/-- The coordinates of the image of a point under an integral matrix. -/
theorem pointsEquiv_matrix (L : N →ₗ[ℤ] N) (e : J ⟶ J) (W : Over S) (x : W ⟶ K.X) (j : I) :
    D.pointsEquiv W (x ≫ (CommGroupScheme.groupHom (D.matrix b L e)).hom.hom) j =
      ∏ i, (D.pointsEquiv W x i ≫ (CommGroupScheme.groupHom e).hom.hom) ^ b.repr (L (b i)) j := by
  simp only [pointsEquiv_apply]
  rw [← comp_groupHom_comp, matrix_proj, comp_groupHom_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [comp_groupHom_zsmul, comp_groupHom_comp]

end Matrices

end PowerCoordinates

section Tuples
variable {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N] (b : Module.Basis I ℤ N)
  {G : Type d} [Monoid G] (ρ : Representation ℤ G N)

/-- The tuples `y` with `∏ i, (ε g (y i)) ^ m_{ij} = y j` for every `g`, where `m` is the
integral matrix of `ρ g` in the basis `b`. -/
def matrixFixedTuples {A : Type e} [CommGroup A] (ε : G → A →* A) : Subgroup (I → A) where
  carrier := {y | ∀ g j, ∏ i, ε g (y i) ^ b.repr (ρ g (b i)) j = y j}
  one_mem' g j := by simp
  mul_mem' {x y} hx hy g j := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib, hx g j, hy g j]
  inv_mem' {x} hx g j := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [Pi.inv_apply, map_inv, inv_zpow, Finset.prod_inv_distrib, hx g j]

theorem mem_matrixFixedTuples {A : Type e} [CommGroup A] (ε : G → A →* A) (y : I → A) :
    y ∈ matrixFixedTuples b ρ ε ↔ ∀ g j, ∏ i, ε g (y i) ^ b.repr (ρ g (b i)) j = y j :=
  Iff.rfl

/-- Fixed tuples correspond under an isomorphism intertwining the endomorphisms. -/
def matrixFixedTuplesCongr {A : Type e} {A' : Type t} [CommGroup A] [CommGroup A']
    {ε : G → A →* A} {ε' : G → A' →* A'} (φ : A ≃* A') (hφ : ∀ g y, φ (ε g y) = ε' g (φ y)) :
    matrixFixedTuples b ρ ε ≃* matrixFixedTuples b ρ ε' := by
  have hφ' : ∀ g z, φ.symm (ε' g z) = ε g (φ.symm z) := fun g z =>
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  exact
  { toFun y := ⟨fun i => φ (y.1 i), fun g j => by
      dsimp only
      rw [← (mem_matrixFixedTuples b ρ ε _).1 y.2 g j, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hφ]⟩
    invFun y := ⟨fun i => φ.symm (y.1 i), fun g j => by
      dsimp only
      rw [← (mem_matrixFixedTuples b ρ ε' _).1 y.2 g j, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hφ']⟩
    left_inv y := Subtype.ext (funext fun i => φ.symm_apply_apply _)
    right_inv y := Subtype.ext (funext fun i => φ.apply_symm_apply _)
    map_mul' x y := Subtype.ext (funext fun i => map_mul φ _ _) }

end Tuples

namespace PowerCoordinates
variable {S : Scheme.{u}} {J K V : CommGroupScheme S} {I : Type v} [Fintype I]
  (D : PowerCoordinates J K I) {N : Type w} [AddCommGroup N] (b : Module.Basis I ℤ N)
  {G : Type d} [Group G] [Fintype G] (C : PowerCoordinates K V G)
  (ρ : Representation ℤ G N) (e : G →* CategoryTheory.End J)

/-- The points of the fixed group of a matrix action are the fixed tuples of points of the
factor. -/
def fixedPointsEquiv (T : Over S) :
    (T ⟶ (C.fixedGroup (D.matrixAction b ρ e)).X) ≃*
      matrixFixedTuples b ρ (fun g => postcomp (e g).asHom T) := by
  let f : (T ⟶ (C.fixedGroup (D.matrixAction b ρ e)).X) →* (I → (T ⟶ J.X)) :=
    (D.pointsEquiv T).toMonoidHom.comp (postcomp (C.fixedInclusion (D.matrixAction b ρ e)) T)
  have hf : ∀ x, f x ∈ matrixFixedTuples b ρ (fun g => postcomp (e g).asHom T) := by
    intro x g j
    have h := ((C.fixed_points (D.matrixAction b ρ e)
      (x ≫ (CommGroupScheme.groupHom (C.fixedInclusion (D.matrixAction b ρ e))).hom.hom)).1
      ⟨x, rfl⟩) g
    have h' := congrFun (congrArg (D.pointsEquiv T) h) j
    exact (D.pointsEquiv_matrix b (ρ g) (e g).asHom T _ j).symm.trans h'
  refine MulEquiv.ofBijective (f.codRestrict _ hf) ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h := (D.pointsEquiv T).injective (congrArg Subtype.val hxy)
    exact (kernelPointsEquiv (CommGroupScheme.groupHom
      (C.coboundary (D.matrixAction b ρ e))) T).injective (Subtype.ext h)
  · let x := (D.pointsEquiv T).symm y.1
    have hx : ∀ g, x ≫ (CommGroupScheme.groupHom (D.matrixAction b ρ e g).asHom).hom.hom = x := by
      intro g
      apply (D.pointsEquiv T).injective
      funext j
      rw [show (D.matrixAction b ρ e g).asHom = D.matrix b (ρ g) (e g).asHom from rfl,
        pointsEquiv_matrix]
      simp only [x, MulEquiv.apply_symm_apply]
      exact (mem_matrixFixedTuples b ρ _ y.1).1 y.2 g j
    obtain ⟨z, hz⟩ := (C.fixed_points (D.matrixAction b ρ e) x).2 hx
    refine ⟨z, Subtype.ext ?_⟩
    change D.pointsEquiv T (postcomp _ T z) = y.1
    rw [postcomp_apply, hz, MulEquiv.apply_symm_apply]

end PowerCoordinates

namespace PowerCoordinates
variable {S : Scheme.{u}} {J K V : CommGroupScheme S} {I : Type v} [Fintype I]
  (D : PowerCoordinates J K I) {N : Type w} [AddCommGroup N] (b : Module.Basis I ℤ N)
  {G : Type d} [Group G] [Fintype G] (C : PowerCoordinates K V G)
  (ρ : Representation ℤ G N) (e : G →* CategoryTheory.End J)

theorem fixedPointsEquiv_apply (T : Over S) (x : T ⟶ (C.fixedGroup (D.matrixAction b ρ e)).X)
    (j : I) :
    (D.fixedPointsEquiv b C ρ e T x).1 j =
      (x ≫ (CommGroupScheme.groupHom (C.fixedInclusion (D.matrixAction b ρ e))).hom.hom) ≫
        (CommGroupScheme.groupHom (D.proj j)).hom.hom := rfl

theorem fixedPointsEquiv_comp {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ (C.fixedGroup (D.matrixAction b ρ e)).X) (j : I) :
    (D.fixedPointsEquiv b C ρ e T' (a ≫ x)).1 j = a ≫ (D.fixedPointsEquiv b C ρ e T x).1 j := by
  change ((a ≫ x) ≫ (CommGroupScheme.groupHom (C.fixedInclusion (D.matrixAction b ρ e))).hom.hom) ≫
      (CommGroupScheme.groupHom (D.proj j)).hom.hom =
    a ≫ ((x ≫ (CommGroupScheme.groupHom (C.fixedInclusion (D.matrixAction b ρ e))).hom.hom) ≫
      (CommGroupScheme.groupHom (D.proj j)).hom.hom)
  simp only [Category.assoc]

end PowerCoordinates

/-- The fixed torus over a field: the fixed group of `G` acting on `𝔾_m^I` through the integral
matrices of `ρ` in the basis `b`. -/
abbrev fixedTorus (k : Type u) [Field k] {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
    (b : Module.Basis I ℤ N) {G : Type d} [Group G] [Fintype G] (ρ : Representation ℤ G N) :
    CommGroupScheme (Spec (.of k)) :=
  (PowerCoordinates.canonical (PowerCoordinates.power (Gm (Spec (.of k))) I) G).fixedGroup
    ((PowerCoordinates.canonical (Gm (Spec (.of k))) I).matrixAction b ρ 1)

namespace UnitRestriction

section Curve
variable {k : Type u} [Field k] {Y : Over (Spec (.of k))} {Z : Scheme.{u}} (p : Z ⟶ Y.left)

/-- The projection from the cover of the curve family of a test scheme to the test scheme. -/
def coverTestProj (T : Over (Spec (.of k))) :
    ((Over.pullback p).obj (family Y T)).left ⟶ T.left :=
  pullback.fst (family Y T).hom p ≫ pullback.fst T.hom Y.hom

theorem coverTestProj_naturality {T T' : Over (Spec (.of k))} (f : T' ⟶ T) :
    ((Over.pullback p).map ((Over.pullback Y.hom).map f)).left ≫ coverTestProj p T =
      coverTestProj p T' ≫ f.left := by
  simp [coverTestProj]

variable {p}

/-- Global functions on the cover of the curve family of a test scheme come from the test
scheme, when the cover is an integral, smooth and proper curve over a separably closed field. -/
theorem coverTestProj_bijective [IsSepClosed k] [IsIntegral Z] [IsProper (p ≫ Y.hom)]
    [Smooth (p ≫ Y.hom)] (T : Over (Spec (.of k))) :
    Function.Bijective (coverTestProj p T).appTop := by
  have hc : coverTestProj p T =
      (pullbackLeftPullbackSndIso T.hom Y.hom p).hom ≫ pullback.fst T.hom (p ≫ Y.hom) :=
    (pullbackLeftPullbackSndIso_hom_fst T.hom Y.hom p).symm
  have : GeometricallyConnected (p ≫ Y.hom) :=
    GeometricallyConnected.of_connectedSpace_of_isSepClosed _
  have hb := Scheme.bijective_appTop_pullback_fst_of_proper_flat (p ≫ Y.hom) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) T.hom
  have : IsIso (pullbackLeftPullbackSndIso T.hom Y.hom p).hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Hom.app (pullbackLeftPullbackSndIso T.hom Y.hom p).hom ⊤))
  rw [hc]
  exact (ConcreteCategory.bijective_of_isIso
    (pullbackLeftPullbackSndIso T.hom Y.hom p).hom.appTop).comp hb

variable [IsSepClosed k] [IsIntegral Z] [IsProper (p ≫ Y.hom)] [Smooth (p ≫ Y.hom)]
  {J : CommGroupScheme Y.left} (E : UnitRestriction p J)

/-- Over the curve family of a test scheme, the restricted units are the units of the test. -/
def curvePoints (T : Over (Spec (.of k))) :
    (family Y T ⟶ J.X) ≃* (T ⟶ (Gm (Spec (.of k))).X) :=
  ((E.points (family Y T)).trans
    (Units.mapEquiv (RingEquiv.ofBijective (coverTestProj p T).appTop.hom
      (coverTestProj_bijective T)).symm.toMulEquiv)).trans (Gm.pointsEquiv _ T).symm

theorem curvePoints_val (T : Over (Spec (.of k))) (x : family Y T ⟶ J.X) :
    (coverTestProj p T).appTop (Gm.pointsEquiv _ T (E.curvePoints T x) : Γ(T.left, ⊤)) =
      (E.points (family Y T) x : Γ(((Over.pullback p).obj (family Y T)).left, ⊤)) := by
  simp only [curvePoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact (RingEquiv.ofBijective _ (coverTestProj_bijective T)).apply_symm_apply _

theorem curvePoints_natural {T T' : Over (Spec (.of k))} (f : T' ⟶ T) (x : family Y T ⟶ J.X) :
    E.curvePoints T' ((Over.pullback Y.hom).map f ≫ x) = f ≫ E.curvePoints T x := by
  apply (Gm.pointsEquiv _ T').injective
  apply Units.ext
  apply (coverTestProj_bijective (p := p) T').1
  rw [curvePoints_val, E.natural, Gm.pointsEquiv_naturality, Units.coe_map, Units.coe_map,
    ← curvePoints_val E T x]
  exact congrArg (fun g => (Scheme.Hom.appTop g).hom
    (Gm.pointsEquiv _ T (E.curvePoints T x) : Γ(T.left, ⊤))) (coverTestProj_naturality p f)

/-- Deck transformations of the cover act trivially on restricted units over curve families. -/
theorem deckMap_family (i : Z ⟶ Z) (hi : i ≫ p = p) [IsIso i] (T : Over (Spec (.of k)))
    (x : family Y T ⟶ J.X) :
    x ≫ (CommGroupScheme.groupHom (E.deckMap i hi)).hom.hom = x := by
  apply (E.points _).injective
  rw [E.deckMap_points]
  apply Units.ext
  rw [Units.coe_map]
  obtain ⟨z, hz⟩ := (coverTestProj_bijective (p := p) T).2 (E.points _ x).val
  rw [← hz]
  have h : deckTest i hi (family Y T) ≫ coverTestProj p T = coverTestProj p T := by
    rw [coverTestProj, deckTest_fst_assoc]
  exact congrArg (fun g => g.appTop z) h

end Curve

section Fixed
variable {k : Type u} [Field k] {Y : Over (Spec (.of k))} {Z : Scheme.{u}} {p : Z ⟶ Y.left}
  [IsSepClosed k] [IsIntegral Z] [IsProper (p ≫ Y.hom)] [Smooth (p ≫ Y.hom)]
  {J K V : CommGroupScheme Y.left} (E : UnitRestriction p J)
  {G : Type d} [Group G] [Fintype G] (σ : G →* Aut (Over.mk p))
  {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
  (U : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V G)
  (ρ : Representation ℤ G N)

local instance deck_isIso_left (g : G) : IsIso (σ g).asIso.hom.left :=
  inferInstanceAs (IsIso (((Over.forget _).mapIso (σ g).asIso).hom))

omit [Fintype G] in
/-- The deck action is trivial on restricted units over curve families. -/
theorem deckAction_family (g : G) (T : Over (Spec (.of k))) (x : family Y T ⟶ J.X) :
    PowerCoordinates.postcomp (E.deckAction σ g).asHom (family Y T) x = x :=
  E.deckMap_family (σ g⁻¹).asIso.hom.left (Over.w _) T x

omit [Fintype G] in
theorem curvePoints_deck (T : Over (Spec (.of k))) (g : G) (y : family Y T ⟶ J.X) :
    E.curvePoints T (PowerCoordinates.postcomp (E.deckAction σ g).asHom (family Y T) y) =
      PowerCoordinates.postcomp ((1 : G →* CategoryTheory.End (Gm (Spec (.of k)))) g).asHom T
        (E.curvePoints T y) := by
  rw [E.deckAction_family σ g T y]
  exact (Category.comp_id _).symm

/-- Sections of the fixed group of the induced action over the curve family of a test scheme
are the points of the fixed torus. -/
def fixedSectionsEquiv (T : Over (Spec (.of k))) :
    (family Y T ⟶ (Q.fixedGroup (E.inducedAction σ U b ρ)).X) ≃* (T ⟶ (fixedTorus k b ρ).X) :=
  ((U.fixedPointsEquiv b Q ρ (E.deckAction σ) (family Y T)).trans
    (matrixFixedTuplesCongr b ρ (E.curvePoints T) (E.curvePoints_deck σ T))).trans
    ((PowerCoordinates.canonical (Gm (Spec (.of k))) I).fixedPointsEquiv b
      (PowerCoordinates.canonical _ G) ρ 1 T).symm

/-- The coordinates of the image of a section are the units given by its coordinates. -/
theorem fixedSectionsEquiv_coord (T : Over (Spec (.of k)))
    (x : family Y T ⟶ (Q.fixedGroup (E.inducedAction σ U b ρ)).X) (j : I) :
    ((PowerCoordinates.canonical (Gm (Spec (.of k))) I).fixedPointsEquiv b
      (PowerCoordinates.canonical _ G) ρ 1 T (E.fixedSectionsEquiv σ U b Q ρ T x)).1 j =
      E.curvePoints T ((U.fixedPointsEquiv b Q ρ (E.deckAction σ) (family Y T) x).1 j) :=
  congrArg (fun z => z.1 j) (MulEquiv.apply_symm_apply
    ((PowerCoordinates.canonical (Gm (Spec (.of k))) I).fixedPointsEquiv b
      (PowerCoordinates.canonical _ G) ρ 1 T)
    (matrixFixedTuplesCongr b ρ (E.curvePoints T) (E.curvePoints_deck σ T)
      (U.fixedPointsEquiv b Q ρ (E.deckAction σ) (family Y T) x)))

theorem fixedSectionsEquiv_natural {T T' : Over (Spec (.of k))} (f : T' ⟶ T)
    (x : family Y T ⟶ (Q.fixedGroup (E.inducedAction σ U b ρ)).X) :
    E.fixedSectionsEquiv σ U b Q ρ T' ((Over.pullback Y.hom).map f ≫ x) =
      f ≫ E.fixedSectionsEquiv σ U b Q ρ T x := by
  apply ((PowerCoordinates.canonical (Gm (Spec (.of k))) I).fixedPointsEquiv b
      (PowerCoordinates.canonical _ G) ρ 1 T').injective
  apply Subtype.ext
  funext j
  refine (E.fixedSectionsEquiv_coord σ U b Q ρ T' _ j).trans ?_
  refine Eq.trans ?_ (PowerCoordinates.fixedPointsEquiv_comp
    (PowerCoordinates.canonical (Gm (Spec (.of k))) I) b (PowerCoordinates.canonical _ G) ρ 1 f
    (E.fixedSectionsEquiv σ U b Q ρ T x) j).symm
  rw [E.fixedSectionsEquiv_coord σ U b Q ρ T x j]
  exact (congrArg (E.curvePoints T') (U.fixedPointsEquiv_comp b Q ρ (E.deckAction σ)
    ((Over.pullback Y.hom).map f) x j)).trans (E.curvePoints_natural f _)

/-- **Finite étale sections.** If the fixed torus is finite and unramified over the field, the
sections of the fixed group over curve families are, naturally in the test scheme, the points
of a finite étale group scheme over the field. -/
theorem fixedGroup_finiteEtaleSections [IsFinite (fixedTorus k b ρ).X.hom]
    [FormallyUnramified (fixedTorus k b ρ).X.hom] :
    ∃ (F : CommGroupScheme (Spec (.of k)))
      (e : ∀ S : Over (Spec (.of k)),
        (family Y S ⟶ (Q.fixedGroup (E.inducedAction σ U b ρ)).X) ≃* (S ⟶ F.X)),
      IsFinite F.X.hom ∧ Etale F.X.hom ∧
      ∀ {S S' : Over (Spec (.of k))} (f : S' ⟶ S)
        (x : family Y S ⟶ (Q.fixedGroup (E.inducedAction σ U b ρ)).X),
        e S' ((Over.pullback Y.hom).map f ≫ x) = f ≫ e S x :=
  ⟨fixedTorus k b ρ, E.fixedSectionsEquiv σ U b Q ρ, inferInstance,
    Etale.of_formallyUnramified_of_flat _, fun f x => E.fixedSectionsEquiv_natural σ U b Q ρ f x⟩

end Fixed

end UnitRestriction

namespace SplitComponent

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)

local notation "ρ" => MonoidHom.comp (cameralRepresentation δ) (Subgroup.subtype (Prod.snd L))

/-- **Finite étale inertia**, the input to Ngô, Lemma 4.8.4. On a geometric curve, if the fixed
torus of the stabilizer of the marked cameral component is finite and unramified, then the
sections of the normalized fixed torus over curve families are, naturally in the test scheme,
the points of a finite étale group scheme over the field. -/
theorem fixedGroup_finiteEtaleSections [IsAlgClosed k]
    (hc : ComponentDeck.CurveProperties A.projection.left (Hitchin.projection X (Over.mk s)))
    [IsFinite (fixedTorus k b ρ).X.hom] [FormallyUnramified (fixedTorus k b ρ).X.hom] :
    ∃ (F₀ : CommGroupScheme (Spec (.of k)))
      (e : ∀ S : Over (Spec (.of k)),
        (family (Over.mk (Hitchin.projection X (Over.mk s))) S ⟶ (Q.fixedGroup (A.fixedAction δ E U b)).X) ≃* (S ⟶ F₀.X)),
      IsFinite F₀.X.hom ∧ Etale F₀.X.hom ∧
      ∀ {S S' : Over (Spec (.of k))} (f : S' ⟶ S)
        (x : family (Over.mk (Hitchin.projection X (Over.mk s))) S ⟶ (Q.fixedGroup (A.fixedAction δ E U b)).X),
        e S' ((Over.pullback (Hitchin.projection X (Over.mk s))).map f ≫ x) = f ≫ e S x := by
  have := hc.integral
  have : IsProper (A.projection.left ≫ (Over.mk (Hitchin.projection X (Over.mk s))).hom) :=
    hc.proper
  have : SmoothOfRelativeDimension 1
      (A.projection.left ≫ (Over.mk (Hitchin.projection X (Over.mk s))).hom) := hc.smooth
  have : Smooth (A.projection.left ≫ (Over.mk (Hitchin.projection X (Over.mk s))).hom) :=
    SmoothOfRelativeDimension.smooth (n := 1) ..
  exact UnitRestriction.fixedGroup_finiteEtaleSections (Y := Over.mk (Hitchin.projection X (Over.mk s))) E A.deck U b Q ρ

end SplitComponent

end Langlands.Ngo.Hitchin
