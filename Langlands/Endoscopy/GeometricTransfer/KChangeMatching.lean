import Langlands.Endoscopy.GeometricTransfer.ArchChangeMatching
import Langlands.Endoscopy.GeometricTransfer.KMatching
import Langlands.Endoscopy.GeometricTransfer.KTranspose

/-! # Common normalization changes for transfer from a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

open ArchIntegrals (StableConverges SI stable factorChange factorChangeDual)

namespace Component
variable (c : Component α) (r : c.Rows E)

abbrev Transversals :=
  letI := c.affineHom
  ∀ δ : r.N.rows E, r.N.Representatives E δ.val

/-- Retain the norm chart, replace the rational orbit representatives and multiply
all factor values by a unit. -/
def changeRows (P : c.Transversals r) (a : ℂˣ) : c.Rows E :=
  letI := c.affineHom
  ⟨r.N, P, fun z => a * r.b z⟩

end Component

variable [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W) (T U : ∀ p : Regular φ, StableRepresentatives φ p)

namespace Component
variable (c : Component α) (r : c.Rows E)

def Law : Prop :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  FactorLaw r.N c.D S r.b ∧ CompatibleMeasures r.N c.D S

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
theorem coherent (hl : Law S c r) : S.Coherent := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  exact hl.2.target

include k T U in
theorem contribution_change (P : c.Transversals r) (a : ℂˣ) (hl : Law S c r)
    (δ : c.regular r) (f : c.orbital.tests.Test) :
    contribution c (c.changeRows r P a) δ f = (a : ℂ) * contribution c r δ f := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  let := c.lie
  exact (row S W k U c (c.changeRows r P a) δ f).symm.trans
    ((ArchIntegrals.row_change S W k T U a r.N c.D c.M c.V c.h r.R P r.b
      (fun z => a * r.b z) hl.1 hl.2 (fun _ => rfl) δ f).trans
      (congrArg ((a : ℂ) * ·) (row S W k T c r δ f)))

end Component

attribute [local instance] indexFintype
variable {K : MW.KSpace} (C : Data K) (R : ∀ i, (C i).Rows E)
  (P : ∀ i, (C i).Transversals (R i)) (a : ℂˣ)

/-- Componentwise changes of representatives with one multiplier for the family. -/
def changeRows (P : ∀ i, (C i).Transversals (R i)) (a : ℂˣ) : ∀ i, (C i).Rows E :=
  fun i => (C i).changeRows (R i) (P i) a

variable (hl : ∀ i, Component.Law S (C i) (R i))

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
include hl in
theorem coherent : S.Coherent :=
  Component.coherent S _ _ (hl K.family.nonempty.some)

include hl in
theorem row_change (δ : regular C R) (f : ∀ i, (C i).orbital.tests.Test) :
    (matching C S W k U (changeRows C R P a)).row δ f = (a : ℂ) * (matching C S W k T R).row δ f := by
  rw [row S W k U C (changeRows C R P a) δ f, row S W k T C R δ f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Component.contribution_change S W k T U (C i) (R i) (P i) a (hl i) ⟨δ.val, δ.property i⟩ (f i)

theorem change_isTransfer (L : I C →ₗ[ℂ] SI S W k T) (hL : (matching C S W k T R).IsTransfer L) :
    (matching C S W k U (changeRows C R P a)).IsTransfer
      ((factorChange S W k T U (coherent S C R hl) a).toLinearEquiv.toLinearMap.comp L) := by
  intro f δ
  exact (ArchIntegrals.factorChange_eval S W k T U (coherent S C R hl) a (L _) δ.val).trans
    ((congrArg ((a : ℂ) * ·) (hL f δ)).trans (row_change S W k T U C R P a hl δ f).symm)

variable (L : I C →L[ℂ] SI S W k T) (L' : I C →L[ℂ] SI S W k U)
  (hL : (matching C S W k T R).IsTransfer L.toLinearMap)
  (hL' : (matching C S W k U (changeRows C R P a)).IsTransfer L'.toLinearMap)
  (hr : (matching C S W k U (changeRows C R P a)).Determines)

include hL hL' hr in
theorem transfer_change (x : I C) : L' x = factorChange S W k T U (coherent S C R hl) a (L x) := by
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
  exact hr.eq_of_eval_eq fun δ => (hL' f δ).trans
    (change_isTransfer S W k T U C R P a hl _ hL f δ).symm

variable (O : Set K.points) (B : Set (rationalPoints H))
  (hc : ∀ g, Continuous (fun p => stable S W k T p g))
  (hc' : ∀ g, Continuous (fun p => stable S W k U p g))
  (A : ∀ i, (C i).supportData (part O i) B (L.comp (inject C i)))
  (A' : ∀ i, (C i).supportData (part O i) B (L'.comp (inject C i)))

include hL hL' hr in
theorem transferOver_change (δ : ArchIntegrals.stableOver S W k U B) :
    transferOver C O B L' hc' A' δ = transferOver C O B L hc A
      (factorChangeDual S W k T U B (coherent S C R hl) a δ) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg δ.val (transfer_change S W k T U C R P a hl L L' hL hL' hr x)

variable (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

omit [IsAffineHom H.X.hom] in
private theorem test_natural {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : X ≃ₗ[ℂ] Y) (x : X ⊗[ℂ] HaarLine.Mes (rationalPoints H)) :
    HaarLine.testCoord dh Y (TensorProduct.congr e (LinearEquiv.refl ℂ _) x) =
      e (HaarLine.testCoord dh X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m =>
    change HaarLine.coord dh m • e f = e (HaarLine.coord dh m • f)
    exact (map_smul e _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsAffineHom H.X.hom] in
private theorem dist_natural {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : X ≃ₗ[ℂ] Y) (x : X ⊗[ℂ] HaarLine.DualMes (rationalPoints H)) :
    HaarLine.distCoord dh Y (TensorProduct.congr e (LinearEquiv.refl ℂ _) x) =
      e (HaarLine.distCoord dh X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m =>
    change HaarLine.dualCoord dh m • e f = e (HaarLine.dualCoord dh m • f)
    exact (map_smul e _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

include hL hL' hr in
theorem measuredTests_change (f : I C ⊗[ℂ] Mes C) :
    measuredTests C L' dh f =
      TensorProduct.congr (factorChange S W k T U (coherent S C R hl) a).toLinearEquiv
        (LinearEquiv.refl ℂ _) (measuredTests C L dh f) := by
  apply (HaarLine.testCoord dh (SI S W k U)).injective
  rw [measuredTests_coord, test_natural, measuredTests_coord]
  exact transfer_change S W k T U C R P a hl L L' hL hL' hr _

set_option maxHeartbeats 800000 in
include hL hL' hr in
theorem transferGeom_change
    (δ : ArchIntegrals.stableOver S W k U B ⊗[ℂ] HaarLine.DualMes (rationalPoints H)) :
    transferGeom C O B L' hc' A' dh δ = transferGeom C O B L hc A dh
      (TensorProduct.congr (factorChangeDual S W k T U B (coherent S C R hl) a)
        (LinearEquiv.refl ℂ _) δ) := by
  have he := dist_natural (X := ↥(ArchIntegrals.stableOver S W k U B))
    (Y := ↥(ArchIntegrals.stableOver S W k T B)) dh
    (factorChangeDual S W k T U B (coherent S C R hl) a) δ
  apply (distCoord C ↥(geomOver C O)).injective
  rw [transferGeom_coord, transferGeom_coord]
  exact (transferOver_change S W k T U C R P a hl L L' hL hL' hr O B hc hc' A A' _).trans
    (congrArg (transferOver C O B L hc A) he.symm)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
