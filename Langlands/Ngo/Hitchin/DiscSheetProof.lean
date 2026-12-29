import Langlands.Ngo.Hitchin.DiscSheetBranch
import Langlands.Ngo.Hitchin.DiscSheet
import Langlands.LocalField.TameLaurentCoordinates

/-! # Orders of a modification on an integral branch -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

/-- The integral branch gives the prescribed generic rotation. The point parameter
has order one on the identity sheet and order zero outside the cyclic subgroup. -/
theorem discSheet : DiscSheetStatement.{u,v} := by
  intro k _ X Z p _ H D v₀ d J E y hy x hx G _ τ h hh F _ _ _ _ _ c θ B _ m hm hmono hy' ψ hψ hτ
  let l : d.branchTest B ⟶ Over.mk p.left := Over.homMk m hm
  have : Mono (d.branchInclusion l) := hmono
  let q : B →+* k := PowerSeries.constantCoeff.comp c.integerEquiv.toRingHom
  have hq : Function.Surjective q := fun x => ⟨algebraMap (PowerSeries k) B (PowerSeries.C x), by
    change PowerSeries.constantCoeff (c.integerEquiv _) = x
    rw [c.integerEquiv_C, PowerSeries.constantCoeff_C]⟩
  let j := Spec.map (CommRingCat.ofHom q)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hq
  have hj : j ≫ Spec.algebraMap (PowerSeries k) B =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k))) := by
    rw [Spec.algebraMap, show j = Spec.map (CommRingCat.ofHom q) from rfl, ← Spec.map_comp]
    congr 1
    ext a
    change PowerSeries.constantCoeff (c.integerEquiv (algebraMap (PowerSeries k) B a)) = _
    rw [c.integerEquiv_base, PowerSeries.constantCoeff_expand]
    rfl
  have hpt : (j ≫ l.left) (IsLocalRing.closedPoint k) = y := by
    have : IsLocalHom q := IsLocalHom.of_surjective _ hq
    change m (PrimeSpectrum.comap q (IsLocalRing.closedPoint k)) = y
    rw [IsLocalRing.comap_closedPoint, hy']
  have hI := d.branchIdeal_maximal l j hj hy hpt
  refine ⟨d.branchRestriction B ≫ l, d.genericPoint, d.branchRotation θ, rfl, rfl, rfl,
    d.rotation_generic θ, d.rotation_lift τ l θ h ψ hψ hτ, d.rotation_ring θ, ?_⟩
  apply d.branch_orders c τ E l hx h hI
  intro g hg he
  change (τ g⁻¹).asIso.hom.left (m (IsLocalRing.closedPoint B)) = y at he
  rw [hy'] at he
  exact hg ((Subgroup.inv_mem_iff _).mp (hh _ he))

end Langlands.Ngo.Hitchin
