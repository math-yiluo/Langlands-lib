import Langlands.GroupScheme.FrobeniusTensorDescent
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.KostantRosenlicht.Points

/-! # Frobenius relations of geometric morphisms on tensor-valued points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FrobeniusPointRelation

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- Points of an affine group over a reduced algebra of finite type over an algebraically
closed extension `K` of `k` are determined by their specializations to `K`. -/
theorem affinePoints_ext {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]
    [Algebra.FiniteType L A] [IsReduced A] {x y : Lie.AffinePoints H A}
    (h : ∀ π : A →ₐ[L] L, Lie.affineMap H (π.restrictScalars k) x =
      Lie.affineMap H (π.restrictScalars k) y) : x = y := by
  apply (Lie.pointCoordinates H).injective
  ext s
  rw [← sub_eq_zero]
  apply KostantRosenlicht.eq_zero_of_forall_algHom (k := L)
  intro π
  have e := congrArg (fun z => Lie.pointCoordinates H z s) (h π)
  simp only at e
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at e
  exact (map_sub π _ _).trans (sub_eq_zero.mpr e)

local notation "K" => AlgebraicClosure k
local notation "ext" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

/-- The Frobenius `x ↦ x ^ q` of the algebraic closure. -/
local notation "Frob" => FrobeniusTensorDescent.frobenius k K

/-- A morphism between the base changes to `K` acting on points over a `K`-algebra. -/
def onPoints {G H : GroupScheme (Spec (CommRingCat.of k))} (f : (ext G).X ⟶ (ext H).X)
    (C : Type u) [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C]
    (x : Lie.AffinePoints G C) : Lie.AffinePoints H C :=
  Lie.affineBaseChangeEquiv k K H C ((Lie.affineBaseChangeEquiv k K G C).symm x ≫ f)

variable {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- The action on points commutes with `K`-algebra maps of the coefficients. -/
theorem onPoints_naturality (f : (ext G).X ⟶ (ext H).X)
    {C C' : Type u} [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C]
    [CommRing C'] [Algebra k C'] [Algebra K C'] [IsScalarTower k K C'] (φ : C →ₐ[K] C')
    (x : Lie.AffinePoints G C) :
    onPoints f C' (Lie.affineMap G (φ.restrictScalars k) x) =
      Lie.affineMap H (φ.restrictScalars k) (onPoints f C x) := by
  have e : (Lie.affineBaseChangeEquiv k K G C').symm (Lie.affineMap G (φ.restrictScalars k) x) =
      Lie.affineMap (ext G) φ ((Lie.affineBaseChangeEquiv k K G C).symm x) := by
    apply (Lie.affineBaseChangeEquiv k K G C').injective
    rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_naturality,
      MulEquiv.apply_symm_apply]
  rw [onPoints, onPoints, e, ← Lie.affineBaseChangeEquiv_naturality]
  congr 1

variable (k) in
/-- The Frobenius on the field factor of `K ⊗[k] B`. -/
abbrev tensorFrobenius [Fintype k] (B : Type u) [CommRing B] [Algebra k B] : K ⊗[k] B →ₐ[k] K ⊗[k] B :=
  TensorGaloisPoint.coefficientConjugate k K B Frob

/-- The `K`-algebra map `K ⊗[k] R → C` extending a `k`-algebra map `R → C`. -/
def scalarLift {R C : Type u} [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
    [Algebra K C] [IsScalarTower k K C] (ω : R →ₐ[k] C) : K ⊗[k] R →ₐ[K] C :=
  Algebra.TensorProduct.lift (Algebra.ofId K C) ω (fun _ _ => Commute.all _ _)

@[simp]
theorem scalarLift_tmul {R C : Type u} [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
    [Algebra K C] [IsScalarTower k K C] (ω : R →ₐ[k] C) (c : K) (r : R) :
    scalarLift ω (c ⊗ₜ[k] r) = algebraMap K C c * ω r := by
  simp [scalarLift, Algebra.TensorProduct.lift_tmul]

theorem scalarLift_includeRight {R C : Type u} [CommRing R] [Algebra k R] [CommRing C]
    [Algebra k C] [Algebra K C] [IsScalarTower k K C] (ω : R →ₐ[k] C) :
    ((scalarLift ω).restrictScalars k).comp Algebra.TensorProduct.includeRight = ω := by
  ext r
  simp [Algebra.TensorProduct.includeRight_apply]

/-- The Frobenius of `K ⊗[k] B` intertwines scalar lifts. -/
theorem tensorFrobenius_comp_scalarLift [Fintype k] {R B : Type u} [CommRing R] [Algebra k R] [CommRing B]
    [Algebra k B] (ω : R →ₐ[k] K ⊗[k] B) :
    (tensorFrobenius k B).comp ((scalarLift ω).restrictScalars k) =
      ((scalarLift ((tensorFrobenius k B).comp ω)).restrictScalars k).comp
        (tensorFrobenius k R) := by
  apply Algebra.TensorProduct.ext
  · ext c
    simp [Algebra.TensorProduct.algebraMap_apply]
  · ext r
    simp [Algebra.TensorProduct.includeRight_apply]

section Universal

variable (G) [IsAffineHom G.X.hom]

/-- The chosen coordinate algebra of `G`, as a type. -/
abbrev Coord : Type u := Lie.coordinateAlgebra G

/-- The universal point of `G` over its coordinate algebra. -/
def universalPoint : Lie.AffinePoints G (Coord G) :=
  (Lie.pointCoordinates G).symm (AlgHom.id _ _)

/-- The universal point extended to `K ⊗[k] R`. -/
def tensorUniversal : Lie.AffinePoints G (K ⊗[k] Coord G) :=
  TensorGaloisPoint.extend k K (Coord G) G (universalPoint G)

variable {G}

/-- Every point over `K ⊗[k] B` is the image of the extended universal point under the
scalar lift of its coordinates. -/
theorem eq_affineMap_tensorUniversal {C : Type u} [CommRing C] [Algebra k C] [Algebra K C]
    [IsScalarTower k K C] (w : Lie.AffinePoints G C) :
    w = Lie.affineMap G ((scalarLift (Lie.pointCoordinates G w)).restrictScalars k)
      (tensorUniversal G) := by
  apply (Lie.pointCoordinates G).injective
  rw [Lie.pointCoordinates_naturality, tensorUniversal, TensorGaloisPoint.extend,
    Lie.pointCoordinates_naturality, universalPoint, Equiv.apply_symm_apply,
    AlgHom.comp_id]
  exact (scalarLift_includeRight _).symm

end Universal

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A Frobenius relation between two geometric morphisms on `K`-points holds on all points
with values in `K ⊗[k] B`, when `G` is smooth over `k`. -/
theorem tensorFrobenius_onPoints [Fintype k] [Smooth G.X.hom] (f g : (ext G).X ⟶ (ext H).X)
    (hfg : ∀ x : Lie.AffinePoints G K, Lie.affineMap H (Frob).toAlgHom (onPoints f K x) =
      onPoints g K (Lie.affineMap G (Frob).toAlgHom x))
    (B : Type u) [CommRing B] [Algebra k B] (w : Lie.AffinePoints G (K ⊗[k] B)) :
    Lie.affineMap H (tensorFrobenius k B) (onPoints f (K ⊗[k] B) w) =
      onPoints g (K ⊗[k] B) (Lie.affineMap G (tensorFrobenius k B) w) := by
  have : Algebra.Smooth k (Coord G) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth G
  have : IsReduced (K ⊗[k] Coord G) :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_of_domain K _
  -- the universal case
  have hU : Lie.affineMap H (tensorFrobenius k (Coord G)) (onPoints f _ (tensorUniversal G)) =
      onPoints g _ (tensorUniversal G) := by
    apply affinePoints_ext (L := AlgebraicClosure k) H
    intro π
    let φ : Coord G →ₐ[k] K := ((Frob).symm.toAlgHom.comp (π.restrictScalars k)).comp
      Algebra.TensorProduct.includeRight
    let π' : K ⊗[k] Coord G →ₐ[K] K := scalarLift φ
    have hπ : (π.restrictScalars k).comp (tensorFrobenius k (Coord G)) =
        (Frob).toAlgHom.comp (π'.restrictScalars k) := by
      apply Algebra.TensorProduct.ext
      · ext c
        simp [π']
        exact π.commutes _
      · ext r
        simp [π', φ, Algebra.TensorProduct.includeRight_apply]
        exact ((Frob).apply_symm_apply _).symm
    have hfix : Lie.affineMap G (tensorFrobenius k (Coord G)) (tensorUniversal G) =
        tensorUniversal G :=
      TensorGaloisPoint.conjugate_extend k K (Coord G) G _ _
    rw [← Lie.affineMap_comp, hπ, Lie.affineMap_comp, ← onPoints_naturality, hfg,
      ← Lie.affineMap_comp, ← hπ, Lie.affineMap_comp, hfix, onPoints_naturality]
  -- the general case
  set ω := Lie.pointCoordinates G w
  set ω' := (tensorFrobenius k B).comp ω
  have hw := eq_affineMap_tensorUniversal w
  have hw' : Lie.affineMap G (tensorFrobenius k B) w =
      Lie.affineMap G ((scalarLift ω').restrictScalars k) (tensorUniversal G) := by
    rw [eq_affineMap_tensorUniversal (Lie.affineMap G (tensorFrobenius k B) w),
      Lie.pointCoordinates_naturality]
  rw [hw', onPoints_naturality, ← hU, ← Lie.affineMap_comp, ← tensorFrobenius_comp_scalarLift,
    Lie.affineMap_comp, ← onPoints_naturality, ← hw]

end Langlands.GroupScheme.FrobeniusPointRelation
