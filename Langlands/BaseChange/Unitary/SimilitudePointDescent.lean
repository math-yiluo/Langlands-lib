import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.GaloisPointDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of similitude points from the algebraic closure -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (AlgebraicClosure F)
local notation "lift" => geometricPointMap (k := k) (F := F)

/-- An automorphism over the test field acts on the geometric points over the ground field. -/
def geometricCoefficientAction (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    G.affinePoints Q →* G.affinePoints Q :=
  G.affinePointMap (CommAlgCat.ofHom (σ.toAlgHom.restrictScalars k))

@[simp] theorem geometricCoefficientAction_lift
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : G.affinePoints P) :
    geometricCoefficientAction G σ (lift G x) = lift G x := by
  let a := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars k
  let s := σ.toAlgHom.restrictScalars k
  have h : s.comp a = a := AlgHom.ext (fun x => σ.commutes x)
  change G.affinePointMap (CommAlgCat.ofHom s) (G.affinePointMap (CommAlgCat.ofHom a) x) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
  exact congrArg (fun f => G.affinePointMap (CommAlgCat.ofHom f) x) h

@[simp] theorem geometricCoefficientAction_coordinates [IsAffine G.X.left]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : G.affinePoints Q)
    (a : AffineCoordinateRing k G.X) :
    GaloisPoint.coordinates k G (AlgebraicClosure F) (geometricCoefficientAction G σ x) a =
      σ (GaloisPoint.coordinates k G (AlgebraicClosure F) x a) := by
  rw [GaloisPoint.coordinates_apply, GaloisPoint.coordinates_apply]
  exact G.affinePointEvaluation_map (CommAlgCat.ofHom (σ.toAlgHom.restrictScalars k)) x a

@[simp] theorem geometricPointMap_coordinates [IsAffine G.X.left]
    (x : G.affinePoints P) (a : AffineCoordinateRing k G.X) :
    GaloisPoint.coordinates k G (AlgebraicClosure F) (lift G x) a =
      algebraMap F (AlgebraicClosure F) (GaloisPoint.coordinates k G F x a) := by
  rw [GaloisPoint.coordinates_apply, GaloisPoint.coordinates_apply]
  exact G.affinePointEvaluation_map
    (CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k)) x a

theorem geometricPointMap_injective [IsAffine G.X.left] :
    Function.Injective (lift G) := by
  intro x y heq
  apply (GaloisPoint.coordinates k G F).injective
  ext a
  apply (algebraMap F (AlgebraicClosure F)).injective
  exact (geometricPointMap_coordinates G x a).symm.trans
    ((congrArg (fun z => GaloisPoint.coordinates k G (AlgebraicClosure F) z a) heq).trans
      (geometricPointMap_coordinates G y a))

/-- An affine geometric point comes from the test field exactly when it is fixed by
every automorphism of its algebraic closure over that field. -/
theorem mem_range_geometricPointMap_iff [CharZero F] [IsAffine G.X.left]
    (x : G.affinePoints Q) :
    x ∈ Set.range (lift G) ↔
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, geometricCoefficientAction G σ x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    exact geometricCoefficientAction_lift G σ y
  · intro hx
    let c := GaloisPoint.coordinates k G (AlgebraicClosure F) x
    have hval (a : AffineCoordinateRing k G.X) :
        c a ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2
      intro σ
      simpa only [geometricCoefficientAction_coordinates] using
        congrArg (fun z => GaloisPoint.coordinates k G (AlgebraicClosure F) z a) (hx σ)
    choose b hb using hval
    let ψ : AffineCoordinateRing k G.X →ₐ[k] F :=
      { toFun := b
        map_zero' := (algebraMap F (AlgebraicClosure F)).injective (by simp only [hb, map_zero])
        map_one' := (algebraMap F (AlgebraicClosure F)).injective (by simp only [hb, map_one])
        map_add' a d := (algebraMap F (AlgebraicClosure F)).injective (by simp only [hb, map_add])
        map_mul' a d := (algebraMap F (AlgebraicClosure F)).injective (by simp only [hb, map_mul])
        commutes' r := (algebraMap F (AlgebraicClosure F)).injective (by
          rw [hb, c.commutes, IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]) }
    refine ⟨(GaloisPoint.coordinates k G F).symm ψ, ?_⟩
    apply (GaloisPoint.coordinates k G (AlgebraicClosure F)).injective
    ext a
    rw [geometricPointMap_coordinates, Equiv.apply_symm_apply]
    exact hb a

section Topology

variable [TopologicalSpace F] [TopologicalSpace (AlgebraicClosure F)]

local instance testPointTopology : TopologicalSpace (G.affinePoints P) :=
  G.affinePointsTopologicalSpace P

local instance geometricPointTopology : TopologicalSpace (G.affinePoints Q) :=
  G.affinePointsTopologicalSpace Q

/-- Continuity of a point-valued map can be checked after a coefficient embedding
that induces the topology on the test field. -/
theorem continuous_iff_geometricPointMap
    (h : IsInducing (algebraMap F (AlgebraicClosure F))) {T : Type*} [TopologicalSpace T]
    (f : T → G.affinePoints P) :
    Continuous f ↔ Continuous (fun t => lift G (f t)) := by
  constructor
  · intro hf
    exact (G.continuous_affinePointMap
      (CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k))
      h.continuous).comp hf
  · intro hf
    apply (G.continuous_affinePoints_iff P _).2
    intro a
    apply h.continuous_iff.2
    have hval (t : T) : G.affinePointEvaluation Q (lift G (f t)) a =
        algebraMap F (AlgebraicClosure F) (G.affinePointEvaluation P (f t) a) :=
      G.affinePointEvaluation_map
        (CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k)) (f t) a
    simpa only [Function.comp_def, hval] using
      (G.continuous_affinePointEvaluation Q a).comp hf

end Topology

end Langlands.BaseChange.Unitary
