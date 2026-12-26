import Langlands.Endoscopy.Cover.QuadraticAuxiliarySection
import Langlands.Endoscopy.Cover.QuadraticWeilLocal

/-! # Auxiliary transfer from the relative Weil section for elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor NormalizedTwoCocycle.Extension
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_ring
  relative_topologicalGroup

variable {F : Type} [NontriviallyNormedField F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
  {u : Fˣ} {χ : (Extension d)ˣ →ₜ* ℂˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hχ : IsChi d χ.toMonoidHom) (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)
  (s : Fˣ) (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (v : AbsoluteValue F ℝ) (t : Fˣ)

/-- Auxiliary twist of test functions in the inverse comparison convention. -/
def auxiliaryTwist : (Extension d)ˣ →ₜ* ℂˣ := (auxiliaryCharacter hr)⁻¹

local notation "ρ" => ContinuousMonoidHom.toMonoidHom (auxiliaryTwist hr)
local notation "θ" => inverseRestriction χ.toMonoidHom
local notation "C" => topologicalChoice d u χ s

omit [CharZero F] [Fact (¬ IsSquare d)] in
theorem lambdaOne_auxiliaryTwist (a : Fˣ) :
    lambdaOne ρ a = auxiliaryCharacter hr (scalarUnits d a) := by
  change ((auxiliaryCharacter hr (scalarUnits d a))⁻¹)⁻¹ = _
  exact inv_inv _

omit [CharZero F] in
theorem auxiliaryThirdTwo_center (a : Fˣ) :
    auxiliaryThirdTwo hχ hr (scalarUnits d a) = (lambdaOne ρ a)⁻¹ := by
  rw [lambdaOne_auxiliaryTwist, auxiliaryThirdTwo_scalar]

/-- The five factors on the induced torus, with ΔIII₂ obtained by comparing
sections of its L-group and with zero extension off matching pairs. -/
def auxiliaryDeltaZero (y : (Extension d)ˣ) (δ : SL(2, F)) : ℂ :=
  let z := hilbertMap d y
  if Matches z δ then
    SL2.splittingSign C t * TransferFactor.deltaII (C).ρ SL2.roots ∅ (C).a (C).chi (SL2.point z) *
      classSign z δ * (auxiliaryThirdTwo hχ hr y : ℂ) * deltaIV v SL2.roots ∅ (SL2.point z)
  else 0

include hl hu in
theorem auxiliaryThirdTwo_torusTerm (y : (Extension d)ˣ) :
    auxiliaryThirdTwo hχ hr y = SL2.torusTerm C (hilbertMap d y) * ρ y := by
  have h := topologicalChoice_spec s hl hu hχ
  have he := sl2Transfer C χ.toMonoidHom s hl hχ h.1 (SL2.cocycleLaw _) h.2.2.2.2
  rw [(he.1 _).2, auxiliaryThirdTwo_apply]
  rfl

include hl hu in
theorem auxiliaryDeltaZero_eq (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ hr s v t y δ = SL2.deltaZero C v t (hilbertMap d y) δ * (ρ y : ℂ) := by
  unfold auxiliaryDeltaZero SL2.deltaZero
  dsimp only
  split
  · rw [auxiliaryThirdTwo_torusTerm hχ hr s hl hu, Units.val_mul, ← mul_assoc, mul_right_comm]
  · exact (zero_mul _).symm

include hl hu in
theorem auxiliaryDeltaZero_mem (δ : SL(2, F)) :
    (fun y => auxiliaryDeltaZero hχ hr s v t y δ) ∈ auxiliarySpace ρ := by
  rw [auxiliarySpace_iff]
  intro y a
  rw [auxiliaryDeltaZero_eq hχ hr s hl hu, auxiliaryDeltaZero_eq hχ hr s hl hu,
    map_mul, hilbertMap_scalarUnits, mul_one, map_mul, Units.val_mul, mul_assoc]

include hl hu in
theorem auxiliaryDeltaZero_change {u' : Fˣ} {χ' : (Extension d)ˣ →ₜ* ℂˣ}
    {r' : Relative d u' → ℂˣ × ℂˣ} (hu' : u' ∉ normSubgroup d)
    (hχ' : IsChi d χ'.toMonoidHom) (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r')
    (s' : Fˣ) (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ' hr' s' v t y δ =
      auxiliaryDeltaZero hχ hr s v t y δ * (↑(auxiliaryCharacter hr y / auxiliaryCharacter hr' y) : ℂ) := by
  rw [auxiliaryDeltaZero_eq hχ' hr' s' hl hu', auxiliaryDeltaZero_eq hχ hr s hl hu,
    topologicalChoice_independent s hl hu hχ v t s' hu' hχ', mul_assoc, ← Units.val_mul]
  change _ = _ * (↑((auxiliaryCharacter hr y)⁻¹ * (_ / _)) : ℂ)
  rw [div_eq_mul_inv, inv_mul_cancel_left]
  rfl

include hl hu in
theorem auxiliaryDeltaZero_pinned (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ hr s v t y δ =
      (pinnedAuxiliary ρ χ.toMonoidHom θ s t δ).val y * rootFactor v δ := by
  let τ : Extension d →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  rw [auxiliaryDeltaZero_eq hχ hr s hl hu, topologicalChoice_deltaZero s hl hu hχ v t τ,
    tateDeltaZero_classical τ hl v t hχ ((hχ.comparison_iff _).mpr rfl) s,
    pinnedAuxiliary, auxiliaryLift_apply, mul_right_comm]

include hu in
theorem auxiliaryDeltaZero_root (p : auxiliaryPullback d) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ hr s v t p.val.1 δ =
      pinnedRoot t p.val.2 δ * (auxiliaryMu ρ hl p : ℂ) * rootFactor v δ := by
  rw [auxiliaryDeltaZero_pinned hχ hr s hl hu,
    pinnedAuxiliary_comparison ρ hl hχ ((hχ.comparison_iff _).mpr rfl) s t p δ]

variable {b : Fˣ} (f : SL(2, F) → ℂ) (L : ℂ) (m : RegularMeasures d b)

/-- The Whittaker-normalized regular identities on every auxiliary lift. -/
def TransfersWeilAuxiliary (A : auxiliarySpace ρ) : Prop :=
  ∀ (z : Torus d) (hz : z.val.val.im ≠ 0) (y : (Extension d)ˣ), hilbertMap d y = z →
    A.val y = orbitSum (m z hz) f (fun δ => L⁻¹ * auxiliaryDeltaZero hχ hr s v t y δ)

include hl hu in
theorem transfersWeilAuxiliary_iff (A : auxiliarySpace ρ) :
    TransfersWeilAuxiliary hχ hr s v t f L m A ↔
      TransfersAuxiliary f v L t ρ χ.toMonoidHom θ s m A := by
  unfold TransfersWeilAuxiliary TransfersAuxiliary
  refine forall_congr' fun z => forall_congr' fun hz => forall_congr' fun y => imp_congr_right fun _ => ?_
  have he : (fun δ => L⁻¹ * auxiliaryDeltaZero hχ hr s v t y δ) =
      (fun δ => (auxiliaryLift ρ (fun w => whittakerClassical χ.toMonoidHom θ L s t w δ)).val y *
        rootFactor v δ) := by
    funext δ
    rw [auxiliaryDeltaZero_pinned hχ hr s hl hu, pinnedAuxiliary, auxiliaryLift_apply,
      auxiliaryLift_apply, whittakerClassical, mul_assoc, mul_assoc, mul_assoc]
  rw [he, auxiliaryOrbitSum]

include hu in
theorem transfersWeilAuxiliary_iff_root (φ : genuineSpace d) :
    TransfersWeilAuxiliary hχ hr s v t f L m (auxiliaryComparison ρ hl φ) ↔
      TransfersRoot f v L t m φ :=
  (transfersWeilAuxiliary_iff hχ hr s hl hu v t f L m _).trans
    (transfersAuxiliary_iff f v L t ρ χ.toMonoidHom θ s hl m hχ
      ((hχ.comparison_iff _).mpr rfl) φ)

end Langlands.Endoscopy.Cover.EndoscopicSL2
