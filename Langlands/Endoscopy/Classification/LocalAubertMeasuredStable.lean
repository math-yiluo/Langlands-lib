import Langlands.Endoscopy.Classification.LocalAubertStableDescent
import Langlands.Representation.Character.WeightedTest

/-! Stable comparisons from measured orbits and character values on representatives. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis MeasureTheory PrincipalCuts SimultaneousTransfer Packet Hecke.TestFunction
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u v w i g r o a l b d

namespace PrincipalCuts
variable {H J : LocalGroup.{g}}

/-- Multiplication by an ordinary character on the group of the stable test. -/
def stableWeight (χ : H.X →* ℂˣ) (hc : IsLocallyConstant fun x => (χ x : ℂ)) :
    SchwartzBruhat H.X →ₗ[ℂ] SchwartzBruhat H.X where
  toFun := Character.weightedTest χ hc
  map_add' := by
    intro f h
    ext x
    exact mul_add _ _ _
  map_smul' := by
    intro c f
    ext x
    exact mul_left_comm _ _ _

theorem Orbit.weight_value (p : Orbit H 1)
    (χ : H.X →* ℂˣ) (hc : IsLocallyConstant fun x => (χ x : ℂ)) (f : SchwartzBruhat H.X) :
    p.value (stableWeight (H := H) χ hc f) = (χ p.point : ℂ) * p.value f := by
  let _ := p.second
  have hi : p.integrand (stableWeight (H := H) χ hc f) =
      fun z => (χ p.point : ℂ) * p.integrand f z := by
    funext z
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    rw [Orbit.integrand_rep, Orbit.integrand_rep]
    have he : χ (x⁻¹ * p.point * x) = χ p.point := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ x)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    exact congrArg (fun z : ℂˣ => (z : ℂ) * f (x⁻¹ * p.point * x)) he
  unfold Orbit.value orbital
  rw [show weightedOrbit _ _ _ _ (⇑(stableWeight (H := H) χ hc f)) = _ from hi,
    integral_const_mul]
  exact mul_left_comm _ _ _

variable {A A' : LocalGroup.{g}} {θ : MulAut A.X} {θ' : MulAut A'.X}
    {R : Row A H θ} {S : Row A' J θ'}

/-- The ambient measure is transported by the group isomorphism. Each
matched orbit uses corresponding discriminants and centralizer measures. -/
structure Row.StableChange (R : Row A H θ) (S : Row A' J θ')
    (e : H.X ≃ₜ* J.X) (χ : H.X →* ℂˣ) (c : ℂˣ) where
  haar : Measure.map e H.haar = J.haar
  indices : R.target ≃ S.target
  orbit : ∀ z : R.target, z.val.Corresponds e (fun _ => rfl) (indices z).val
  weight : ∀ z : R.target, c * χ z.val.point = 1

theorem Row.StableChange.evaluate {e : H.X ≃ₜ* J.X} {χ : H.X →* ℂˣ} {c : ℂˣ}
    (a : R.StableChange S e χ c) (hc : IsLocallyConstant fun x => (χ x : ℂ))
    (f : SchwartzBruhat H.X) :
    R.stableForm f = (c : ℂ) * S.stableForm
      (pullback e.symm.toHomeomorph (stableWeight (H := H) χ hc f)) := by
  let t := stableWeight (H := H) χ hc f
  simp only [Row.stableForm, LinearMap.sum_apply]
  rw [← Finset.sum_coe_sort R.target, ← Finset.sum_coe_sort S.target,
    ← Equiv.sum_comp a.indices, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have eq : z.val.value t = (a.indices z).val.value (pullback e.symm.toHomeomorph t) := by
    apply (a.orbit z).value_eq a.haar
    intro x
    exact congrArg t.val (e.symm_apply_apply x).symm
  change z.val.value f = (c : ℂ) * (a.indices z).val.value (pullback e.symm.toHomeomorph t)
  rw [← eq, show z.val.value t = _ from z.val.weight_value χ hc f,
    ← mul_assoc, ← Units.val_mul, a.weight z, Units.val_one, one_mul]

end PrincipalCuts

namespace PacketTable.Side
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}
    {p q : B.Side x M} {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    (Z : q.PrincipalChart.{u,v,w,i,g,r,o,a,b,b,d} D row)

/-- Coordinates for the connected principal target. The section need
only be a right inverse. The action on classes comes from point maps. -/
structure PrincipalChart.StableCoordinates where
  test : Z.A.stable.Test →ₗ[ℂ] SchwartzBruhat (connected (B.group q.key)).X
  atTarget : ∀ t, restrict (B.group q.key) (q.atKey rfl (Z.target t)).val = test t
  lift : SchwartzBruhat (connected (B.group q.key)).X →ₗ[ℂ] Z.A.stable.Test
  right : Function.RightInverse lift test
  move : Z.A.F.aut (Z.A.F.top Z.A.e) →
    (connected (B.group q.key)).X ≃ₜ* (connected (B.group q.key)).X
  action : ∀ σ h, Z.A.stable.classOf (lift (pullback (move σ).symm.toHomeomorph h)) =
    σ.val (Z.A.stable.classOf (lift h))

namespace TwistRows
variable (Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D) {Z}
    (P : Z.StableCoordinates)

/-- A character on the changed connected factor and an isomorphism to
the original factor, with a measured comparison for every symmetry. -/
structure StableOrbits where
  iso : (connected (B.group p.key)).X ≃ₜ* (connected (B.group q.key)).X
  χ : (connected (B.group p.key)).X →* ℂˣ
  smooth : IsLocallyConstant fun x => (χ x : ℂ)
  change : ∀ R : Y.source, ∀ σ, R.val.StableChange (Y.partner R).val
    (iso.trans (P.move σ)) χ (Y.ratio R)

variable {Y P} (C : Y.StableOrbits P)

def StableOrbits.transport :
    SchwartzBruhat (connected (B.group p.key)).X →ₗ[ℂ] Z.A.stable.Test :=
  P.lift.comp ((pullback C.iso.symm.toHomeomorph).toLinearMap.comp
    (stableWeight (H := connected (B.group p.key)) C.χ C.smooth))

theorem StableOrbits.sample (h : SchwartzBruhat (connected (B.group p.key)).X)
    (R : Y.source) (σ : ↥(Z.A.F.aut (Z.A.F.top Z.A.e))) :
    ∃ t, Z.A.stable.classOf t = σ.val (Z.A.stable.classOf (C.transport h)) ∧
      R.val.stableForm h = (Y.ratio R : ℂ) * (Y.partner R).val.stableForm (P.test t) := by
  let f := pullback C.iso.symm.toHomeomorph
    (stableWeight (H := connected (B.group p.key)) C.χ C.smooth h)
  refine ⟨_, P.action σ f, ?_⟩
  rw [P.right _]
  exact (C.change R σ).evaluate C.smooth h

variable [Finite (Z.A.F.aut (Z.A.F.top Z.A.e))]

/-- Construct the projected generators with no comparison of stable
orbital integrals as an input. -/
def StableOrbits.generators (proj : Z.A.LocalProjection) (symm : Z.A.RestrictionSymmetry) :
    (Y.descended Z P.test P.atTarget).Generators :=
  Y.averagedGenerators Z P.test P.atTarget proj symm C.transport
    (fun h _ R σ hσ => C.sample h R ⟨σ,hσ⟩)

end TwistRows
end PacketTable.Side
end Langlands.Endoscopy.Classification
