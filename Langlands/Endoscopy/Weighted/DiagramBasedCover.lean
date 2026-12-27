import Langlands.Endoscopy.Weighted.DiagramTorusActions

/-! # Pinned equivariance of the derived covering map -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.DiagramDerivedCover
open GroupScheme Nonstandard LocalDuality DiagramActionsProof
open Langlands.LinearAlgebra.RootDatumEllipticDescent

section Lattices
variable {A M : BasedDatum.{0,0,0}} (e : A.Y →ₗ[ℤ] M.Y) (j : A.I ≃ M.I)
  (hc : ∀ i, e (A.datum.coroot i) = M.datum.coroot (j i))
  (hb : ∀ i, i ∈ A.simple ↔ j i ∈ M.simple)

include hc hb in
private theorem remove (a : basedAutomorphisms A.datum A.base)
    (m : basedAutomorphisms M.datum M.base) (w : A.datum.weylGroup)
    (hw : ∀ y, m.val.coweightEquiv.symm (e y) =
      e ((w.val * a.val).coweightEquiv.symm y)) :
    ∀ y, e (a.val.coweightEquiv.symm y) = m.val.coweightEquiv.symm (e y) := by
  have hi (i : A.I) : j ((w.val * a.val).indexEquiv i) = m.val.indexEquiv (j i) := by
    apply M.datum.coroot.injective
    rw [← hc, coroot_indexEquiv, coroot_indexEquiv, ← hc, hw]
  have he : w.val * a.val ∈ basedAutomorphisms A.datum A.base := by
    intro i
    change i ∈ A.simple ↔ (w.val * a.val).indexEquiv i ∈ A.simple
    rw [hb, hb ((w.val * a.val).indexEquiv i), hi]
    exact m.property _
  have hw' : w.val ∈ basedAutomorphisms A.datum A.base :=
    (mul_mem_cancel_right a.property).mp he
  have h1 : w.val = 1 := congrArg Subtype.val (weyl_eq_one_of_mem_based A.base w hw')
  rw [h1, one_mul] at hw
  exact fun y => (hw y).symm

include hc hb in
theorem star_of_corrected (hr : ∀ i y, M.datum.root' (j i) (e y) = A.datum.root' i y)
    (a : basedAutomorphisms A.datum A.base) (m : basedAutomorphisms M.datum M.base)
    (u : A.datum.weylGroup) (w : M.datum.weylGroup)
    (hw : ∀ y, (w.val * m.val).coweightEquiv.symm (e y) =
      e ((u.val * a.val).coweightEquiv.symm y)) :
    ∀ y, e (a.val.coweightEquiv.symm y) = m.val.coweightEquiv.symm (e y) := by
  obtain ⟨v, hv, he⟩ := DiagramLieCoverLattice.weyl_to_A e j hr hc (inv_mem w.property)
  apply remove e j hc hb a m ⟨v * u.val, mul_mem hv u.property⟩
  intro y
  have h := congrArg (w.val⁻¹).coweightEquiv.symm (hw y)
  rw [← cw_symm_mul, inv_mul_cancel_left, he, ← cw_symm_mul, ← mul_assoc] at h
  exact h

end Lattices

variable {F K : Type} [Field F] [Field K] [Algebra F K] {a m : DiagramPinned F K}
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The pinned covering map from a based comparison over a rational torus map. -/
def ofTorus (π : a.group ⟶ m.group)
    (hp : ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ m.group) (p : a.group ⟶ D),
      IsSimplyConnectedDerivedCover i p ∧ π = p ≫ i)
    (t : a.pin.torus ⟶ m.pin.torus)
    (ht : a.pin.toSplitPinning.inclusion ≫ (𝔹).map π =
      CommGroupScheme.groupHom ((𝕋).map t) ≫ m.pin.toSplitPinning.inclusion)
    (j : a.datum.I ≃ m.datum.I) (hb : ∀ i, i ∈ a.datum.simple ↔ j i ∈ m.datum.simple)
    (hr : ∀ i, (𝕋).map t ≫ m.pin.rootDatum.root (j i) = a.pin.rootDatum.root i)
    (hc : ∀ i, a.pin.rootDatum.coroot i ≫ (𝕋).map t = m.pin.rootDatum.coroot (j i)) :
    DiagramDerivedCover a m := by
  let e : a.datum.Y →ₗ[ℤ] m.datum.Y := RealTorusSpace.cocharacterMapInt ((𝕋).map t)
  have hr' (i : a.datum.I) (y : a.datum.Y) :
      m.datum.datum.root' (j i) (e y) = a.datum.datum.root' i y := by
    change m.pin.rootDatum.toLinearMap (m.pin.rootDatum.root (j i)) (y ≫ (𝕋).map t) =
      a.pin.rootDatum.toLinearMap (a.pin.rootDatum.root i) y
    rw [m.pin.isRootDatum.1, a.pin.isRootDatum.1, ← hr]
    exact congrArg (gmEndEquiv K) (Category.assoc y ((𝕋).map t) (m.pin.rootDatum.root (j i)))
  refine ⟨π, e, j, hp, fun y => ?_, hr', hc, fun σ => ?_⟩
  · rw [ht]
    exact (Category.assoc (CommGroupScheme.groupHom y)
      (CommGroupScheme.groupHom ((𝕋).map t)) m.pin.toSplitPinning.inclusion).symm
  · obtain ⟨u, hu⟩ := a.actualAction σ
    obtain ⟨w, hw⟩ := m.actualAction σ
    apply star_of_corrected e j hc hb hr' (pinningStar a.pin σ) (pinningStar m.pin σ) u w
    intro y
    exact (hw (e y)).trans ((cocharacterLattice.galoisRepresentation_postcompose F K t σ y).trans
      (congrArg e (hu y).symm))

end Langlands.Endoscopy.Weighted.DiagramDerivedCover
