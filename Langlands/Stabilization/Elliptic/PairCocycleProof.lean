import Langlands.Stabilization.Elliptic.PairCocycle
import Langlands.Stabilization.Elliptic.KottwitzBoundaryProof

/-! # Local splitting of the cocycle of a Kottwitz element -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Endoscopy.LocalDuality
open KottwitzBoundaryProof Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PairLift

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Γ" => Gal(AlgebraicClosure F/F)
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G)

theorem act_mul (σ τ : Γ) (u : TorusDualPoints a) :
    act a (σ * τ) u = act a σ (act a τ u) :=
  congrArg (mulPoint a) (torusAct_mul a σ τ (addPoint a u))

theorem act_quotient (σ : Γ) (v u : TorusDualPoints a) :
    act a σ (v * u⁻¹) = act a σ v * (act a σ u)⁻¹ := rfl

/-- Conjugation on a central point can be computed using the particular lift
that realizes the Galois action of the torus. -/
theorem conj_central {v : TorusDualPoints a} (hv : M.embed a v ∈ Endoscopy.Data.center L)
    {x : ComplexGL L.n} {σ : Γ} (hx : (x, σ) ∈ L.group) :
    x * M.embed a v * x⁻¹ = M.embed a (act a σ v) := by
  obtain ⟨g, hg, hact⟩ := (M.isDual a).2.2.2.2.2 σ
  have h : g⁻¹ * x ∈ L.dual := by
    change (g⁻¹ * x, (1 : Γ)) ∈ L.group
    simpa using L.group.mul_mem (L.group.inv_mem hg) hx
  have he := Subgroup.mem_centralizer_iff.mp hv.2 _ h
  unfold act
  rw [← hact v]
  calc
    _ = g * (g⁻¹ * x * M.embed a v) * x⁻¹ := by group
    _ = _ := by rw [he]; group

private theorem quotient_mul {Y : Type} [Group Y] (x y z : Y) :
    x * y⁻¹ * (y * z⁻¹) = x * z⁻¹ := by group

variable (hc : ∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L)
include hc

theorem quotient_central {v u : TorusDualPoints a} (h : toScDual a v = toScDual a u) :
    M.embed a (v * u⁻¹) ∈ Endoscopy.Data.center L := by
  apply hc
  rw [map_mul, show toScDual a u⁻¹ = (toScDual a u)⁻¹ from map_inv (toScDual a) u, h]
  exact mul_inv_cancel (toScDual a u)

theorem cocycle_central {u : TorusDualPoints a} (hu : toScDual a u ∈ fixedDual (scAction a))
    (σ : Γ) : cocycle M a u σ ∈ Endoscopy.Data.center L := by
  apply quotient_central M a hc
  symm
  apply MonoidHom.ext
  intro y
  change u (ofAdd (torusAction a σ⁻¹ (a.corootMap (AlgebraicClosure F) y.toAdd))) = _
  rw [a.corootMap_galois]
  exact hu σ⁻¹ y.toAdd

/-- The quotient defines a continuous central cocycle for the ambient L-group. -/
theorem isCocycle [NumberField F] {u : TorusDualPoints a}
    (hu : toScDual a u ∈ fixedDual (scAction a)) : IsCocycle L (cocycle M a u) := by
  refine ⟨?_, cocycle_central M a hc hu, ?_⟩
  · exact ((torusAct_locallyConstant a (addPoint a u)).comp
      (fun f => M.embed a (u * (mulPoint a f)⁻¹))).continuous
  · rintro ⟨x, σ⟩ hx τ
    have hτ : M.embed a (u * (act a τ u)⁻¹) ∈ Endoscopy.Data.center L :=
      cocycle_central M a hc hu τ
    change cocycle M a u (σ * τ) = cocycle M a u σ * (x * cocycle M a u τ * x⁻¹)
    unfold cocycle
    rw [conj_central M a hτ hx, act_quotient, act_mul, ← map_mul]
    congr 1
    exact (quotient_mul u (act a σ u) (act a σ (act a τ u))).symm

/-- The ratio of a locally fixed lift to the original one trivializes the
restriction of the central cocycle to the corresponding group. -/
theorem locallyTrivial {u : TorusDualPoints a} {κ : fixedDual (scAction a)}
    (hu : toScDual a u = κ.val) {Δ : Type} [Group Δ] {d : Δ →* Γ}
    (hκ : κ ∈ liftableAt a d) : IsLocallyTrivialAt L (cocycle M a u) d := by
  obtain ⟨v, hv, he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hκ)
  have hz := quotient_central M a hc (he.trans hu.symm)
  refine ⟨_, hz, fun τ x hx => ?_⟩
  have hvτ : act a (d τ) v = v := by
    apply MonoidHom.ext
    intro y
    change v (ofAdd (torusAction a (d τ)⁻¹ y.toAdd)) = _
    rw [← map_inv]
    exact hv τ⁻¹ y.toAdd
  apply mul_right_cancel (b := x⁻¹)
  rw [mul_inv_cancel_right, conj_central M a hz hx, act_quotient, hvτ]
  unfold cocycle
  rw [← map_mul]
  congr 1
  exact quotient_mul v u (act a (d τ) u)

end PairLift

/-- A Kottwitz element admits a lift with locally trivial central cocycle. -/
theorem pairCocycle : PairCocycleStatement := by
  intro F _ _ G L M a hc κ
  obtain ⟨u, hu⟩ := exists_lift a κ.val.val
  have hfix : toScDual a u ∈ fixedDual (scAction a) := hu.symm ▸ κ.val.property
  obtain ⟨hfin, hinf⟩ := Subgroup.mem_inf.mp κ.property
  refine ⟨u, hu, PairLift.isCocycle M a hc hfix, fun v => ?_, fun w => ?_⟩
  · exact PairLift.locallyTrivial M a hc (κ := κ.val) hu (Subgroup.mem_iInf.mp hfin v)
  · exact PairLift.locallyTrivial M a hc (κ := κ.val) hu (Subgroup.mem_iInf.mp hinf w)

end Langlands.Stabilization.Elliptic
