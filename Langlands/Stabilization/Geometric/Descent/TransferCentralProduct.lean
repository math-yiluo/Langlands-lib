import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Endoscopy.TransferFactor.TorusProductProof
import Langlands.Endoscopy.TransferFactor.TorusLocalizationProof

/-! # Cancellation of the central character in transfer factor descent -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open Langlands.Global Langlands.Endoscopy.TransferFactor.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u w

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open GroupScheme GroupScheme.GaloisPointComparison

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
  {z : rationalPoints H} {η₀ : Place F → ℂˣ} {S : Finset (Place F)}

/-- The central multiplier evaluated in a single global maximal torus.
 The Weil cocycle representing the character may change by local coboundaries. -/
structure CentralMultiplier (z : rationalPoints H) (η₀ : Place F → ℂˣ) where
  central : CentralSection z
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  inclusion : torus.toGrp ⟶ H
  maximal : IsMaximalTorus inclusion
  point : rationalPoints torus.toGrp
  lift : rationalPoints.map inclusion point = z
  pairings : WeilPairings.{u,w} torus
  family : IsDeltaTwoFamily pairings (rationalCoeffEquiv F torus.toGrp point) η₀

/-- Outside the transfer set one can instead evaluate the same scalar
 in a closed group of local points with a character trivial on compact subgroups. -/
def UnramifiedValue (z : rationalPoints H) (v : Place F) (a : ℂˣ) : Prop :=
  ∃ (B : Subgroup (PlaceGroupPoints F H v)) (_ : IsClosed (B : Set (PlaceGroupPoints F H v)))
    (x : B) (χ : B →* ℂˣ), x.val = localSection z v ∧ χ x = a ∧
    ∀ U : Subgroup B, IsCompact (U : Set B) → U ≤ χ.ker

theorem UnramifiedValue.eq_one {v : Place F} {a : ℂˣ} (h : UnramifiedValue z v a)
    (hb : BoundedOutside S z) (hv : v ∉ S) : a = 1 := by
  obtain ⟨B, hc, x, χ, hx, rfl, hχ⟩ := h
  obtain ⟨U, hu, hz⟩ := hb v hv
  have hk : IsCompact (U.comap B.subtype : Set B) :=
    hc.isClosedEmbedding_subtypeVal.isCompact_preimage hu
  exact hχ _ hk (show x.val ∈ U from hx.symm ▸ hz)

namespace CentralMultiplier

variable (m : CentralMultiplier.{u,w} z η₀)

include m in
theorem product : HasFiniteProduct η₀ 1 :=
  (torusProduct.{u,w} Elliptic.globalTorusTateNakayama torusLocalization (F := F)).2
    m.pairings _ η₀ m.family

include m in
theorem product_on (h : ∀ v ∉ S, η₀ v = 1) : (∏ v : S, (η₀ v.val : ℂ)) = 1 := by
  have hs : Function.mulSupport η₀ ⊆ (S : Set (Place F)) := fun v hv =>
    Classical.byContradiction fun hn => hv (h v hn)
  have he : ∏ v ∈ S, η₀ v = 1 := (finprod_eq_prod_of_mulSupport_subset η₀ hs).symm.trans m.product.2
  have ht : (∏ v : S, η₀ v.val) = 1 := (Finset.prod_attach S η₀).trans he
  have h := congrArg (Units.coeHom ℂ) ht
  rw [map_prod, map_one] at h
  exact h

include m in
/-- A fixed transfer set suffices when the lift is bounded and the outside
 evaluations come from unramified characters. -/
theorem cancel (hb : BoundedOutside S z) (hu : ∀ v ∉ S, UnramifiedValue z v (η₀ v)) :
    (∏ v : S, (η₀ v.val : ℂ)) = 1 :=
  m.product_on fun v hv => (hu v hv).eq_one hb hv

include m in
/-- For a fixed family the product formula alone suffices after enlarging the set. -/
theorem eventually_cancel : ∀ᶠ S : Finset (Place F) in atTop, (∏ v : S, (η₀ v.val : ℂ)) = 1 := by
  filter_upwards [eventually_ge_atTop m.product.1.toFinset] with S hS
  apply m.product_on
  intro v hv
  by_contra h
  exact hv (hS (m.product.1.mem_toFinset.mpr h))

end CentralMultiplier
end Langlands.Stabilization.Geometric.Descent.Transfer
