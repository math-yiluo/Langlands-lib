import Langlands.Endoscopy.TwistedTransferFactor.SourceParameter
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof

/-! # Pulling back the dual source parameter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SourceTorus

private theorem of_boundary {W A A' D : Type*} [Group W] [CommGroup A] [CommGroup A']
    [CommGroup D] {C : TorusComplex W A D} {C' : TorusComplex W A' D}
    (f : C.Map C') (hi : Function.Injective f.f₀) (hi' : Function.Injective f.f₁)
    {x y} (hx : C.regular x.1) (hy : C'.IsCycle y) (u : A')
    (h : f.push x = y * C'.boundary u) : C.IsCycle x := by
  have h₀ (w : W) : f.f₀ (x.1 w) = y.1 w * (u⁻¹ * C'.act₀ w u) :=
    congrArg (fun z => z.1 w) h
  have h₁ : f.f₁ x.2 = y.2 * C'.d u := congrArg Prod.snd h
  refine ⟨hx, fun w v => hi ?_, fun w => hi' ?_⟩
  · rw [map_mul, f.eq₀, h₀, h₀, h₀, hy.2.1, map_mul, MulAut.mul_apply, map_mul,
      map_mul, map_inv]
    rw [mul_mul_mul_comm (y.1 w) (u⁻¹ * C'.act₀ w u), mul_assoc u⁻¹,
      mul_inv_cancel_left]
  · rw [f.comm, map_mul, map_inv, f.eq₁, h₀, h₁, map_mul, hy.2.2,
      map_mul, map_inv, C'.equivariant, map_mul, mul_inv_rev]
    rw [mul_mul_mul_comm, mul_comm (C'.d u)⁻¹]

private theorem inverse_eq {A : Type*} [CommGroup A] (x y z : A) :
    (x * y⁻¹ * z⁻¹)⁻¹ = z * (x⁻¹ * y) := by
  rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_comm y]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} (B : SourceTorus α p)

local notation "K" => AlgebraicClosure F
local notation "hG" => B.A.isCover.isConnectedReductive

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem res_central (z : Points (fundamentalGroup F G K hG)) :
    B.res (B.central z) = 1 := by
  apply MonoidHom.ext
  intro ν
  have h : B.A.projection K (B.A.corootMap K ν.toAdd) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  change z (Multiplicative.ofAdd (B.A.comparison K (chosenChoice F G hG)
    (B.A.projection K (B.A.corootMap K ν.toAdd)))) = 1
  rw [h, map_zero, ofAdd_zero, map_one]

private theorem central_act (w : WeilSide F) (z : Points (fundamentalGroup F G K hG)) :
    B.central (dualAct (weilProjection F) (fundamentalGroupGalois F G K hG) w z) =
      B.onT w (B.central z) := by
  apply MonoidHom.ext
  intro ν
  have h := ((algebraicFundamentalGroupComparison F K G hG).1 B.A
    (chosenChoice F G hG)).2.2.2.1 (weilProjection F w)⁻¹ (B.A.projection K ν.toAdd)
  exact congrArg (fun x => z (Multiplicative.ofAdd x)) h.symm

private theorem central_cycle (a : Cochain K (WeilSide F) hG)
    (ha : Cocycle (weilProjection F) hG a) (hc : ∀ ν, Continuous fun w => a w ν) :
    B.dualAbelian.IsCycle (B.central ∘ a, 1) := by
  refine ⟨fun ν => hc (Multiplicative.ofAdd (B.A.comparison K (chosenChoice F G hG)
    (B.A.projection K ν.toAdd))), fun w v => ?_, fun w => ?_⟩
  · change B.central (a (w * v)) = B.central (a w) * B.onT w (B.central (a v))
    rw [ha, map_mul, B.central_act]
  · change B.res (B.central (a w)) = 1⁻¹ * B.dualAbelian.act₁ w 1
    rw [B.res_central, map_one]
    exact (inv_mul_cancel (1 : B.dualSc)).symm

omit [CharZero F] in
private theorem push_kappa {a : Cochain K (WeilSide F) hG} {s : B.dualT}
    {b : WeilSide F → B.dualV} (hb : B.Compatible a s b) :
    B.pullback.push (B.kappa s b) = (B.central ∘ a, 1) * B.dualAbelian.boundary s := by
  refine Prod.ext (funext fun w => ?_) ?_
  · change (b w).val⁻¹ = B.central (a w) * (s⁻¹ * B.onT w s)
    rw [hb]
    exact inverse_eq s (B.onT w s) (B.central (a w))
  · exact (one_mul (B.res s)).symm

end SourceTorus

theorem sourceParameter : SourceParameterStatement.{u} := by
  intro F _ _ _ _ _ G α p B
  refine ⟨B.res_central, fun a ha hc => ?_⟩
  have h := B.central_cycle a ha hc
  refine ⟨h, fun s b hb hcont => ?_⟩
  have eq := B.push_kappa hb
  refine ⟨SourceTorus.of_boundary B.pullback Subtype.val_injective (fun _ _ h => h)
    (fun ν => ?_) h s eq, eq⟩
  exact (hcont ν).inv

end Langlands.Endoscopy.TwistedTransferFactor
