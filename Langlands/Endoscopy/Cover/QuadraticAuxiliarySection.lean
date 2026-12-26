import Langlands.Endoscopy.Cover.QuadraticAuxiliaryKernel
import Langlands.Endoscopy.Cover.QuadraticWeilAuxiliary

/-! # The χ-section inside the elliptic auxiliary L-group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 NormalizedTwoCocycle.Extension Data.SL2EllipticTorus
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_ring
  relative_topologicalGroup auxiliaryTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)] {u : Fˣ}
  {χ : (Extension d)ˣ →ₜ* ℂˣ} (hχ : IsChi d χ.toMonoidHom)
local notation "W" => Relative d u
local notation "U" => MonoidHom.ker (parity d u)
local notation "H" => endoscopicGroup U (parity_index d u)
local notation "B" => AuxiliaryLGroup U (parity_index d u)
local notation "I₀" => unitLift d u

/-- The graph of the χ-matrix in the endoscopic extension. -/
def relativeChiSection (u : Fˣ) : Relative d u →ₜ* endoscopicGroup (parity d u).ker (parity_index d u) where
  toFun w := ⟨(relativeChiMatrix u χ.toMonoidHom w, w), chiValue d u χ.toMonoidHom w, by
    rw [relativeChiMatrix_apply hχ, relativeSection, mul_inv_cancel_right]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' g h := Subtype.ext (Prod.ext (map_mul _ g h) rfl)
  continuous_toFun := ((relativeChiMatrix_continuous u hχ).prodMk continuous_id).subtype_mk _

variable {r : Relative d u → ℂˣ × ℂˣ} (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- The section compared with the standard splitting of the induced torus. -/
def auxiliaryChiSection : W →ₜ* B :=
  (auxiliaryEmbedding U (parity_index d u) hr (parity_open d u)).comp (relativeChiSection hχ u)

theorem auxiliaryChiSection_apply (w : W) :
    auxiliaryChiSection hχ hr w = ⟨dualHilbert (chiValue d u χ.toMonoidHom w) * r w, w⟩ :=
  (auxiliaryEmbedding_spec U (parity_index d u) hr (parity_open d u)).2
    (relativeChiSection hχ u w) _ (relativeChiMatrix_apply hχ w)

theorem auxiliaryChiSection_right (w : W) : (auxiliaryChiSection hχ hr w).right = w := by
  rw [auxiliaryChiSection_apply]

theorem auxiliaryChiSection_unit (y : (Extension d)ˣ) :
    (auxiliaryChiSection hχ hr (I₀ y)).left =
      dualHilbert (χ y ^ 2) * (auxiliaryCharacter hr y, auxiliaryCharacter hr (star y)) := by
  rw [auxiliaryChiSection_apply, chiValue_eq, auxiliaryCharacter_unit hr]
  rfl

/-- The inverse first dual coordinate on the embedded Weil kernel. -/
def auxiliaryThirdTwo : (Extension d)ˣ →ₜ* ℂˣ where
  toFun y := (auxiliaryChiSection hχ hr (I₀ y)).left.1⁻¹
  map_one' := by rw [map_one, map_one]; exact inv_one
  map_mul' y z := by
    rw [auxiliaryChiSection_unit, auxiliaryChiSection_unit, auxiliaryChiSection_unit,
      Prod.fst_mul, Prod.fst_mul, Prod.fst_mul, map_mul, map_mul, mul_pow]
    change ((χ y ^ 2 * χ z ^ 2) * (auxiliaryCharacter hr y * auxiliaryCharacter hr z))⁻¹ =
      (χ y ^ 2 * auxiliaryCharacter hr y)⁻¹ * (χ z ^ 2 * auxiliaryCharacter hr z)⁻¹
    rw [mul_mul_mul_comm, mul_inv]
  continuous_toFun := by
    have hc : Continuous (fun x : B => (x.left, x.right)) := continuous_induced_dom
    exact (hc.fst.fst.comp ((auxiliaryChiSection hχ hr).continuous.comp
      (unitLift_continuous d u))).inv

theorem auxiliaryThirdTwo_apply (y : (Extension d)ˣ) :
    auxiliaryThirdTwo hχ hr y =
      inverseRestriction χ.toMonoidHom (hilbertMap d y) * (auxiliaryCharacter hr y)⁻¹ := by
  change (auxiliaryChiSection hχ hr (I₀ y)).left.1⁻¹ = _
  rw [auxiliaryChiSection_apply]
  exact auxiliaryCharacter_thirdTwo hr hχ y

theorem auxiliaryThirdTwo_scalar (a : Fˣ) :
    auxiliaryThirdTwo hχ hr (scalarUnits d a) = (auxiliaryCharacter hr (scalarUnits d a))⁻¹ := by
  rw [auxiliaryThirdTwo_apply, hilbertMap_scalarUnits, map_one, one_mul]

theorem auxiliaryThirdTwo_eq_iff {r' : Relative d u → ℂˣ × ℂˣ}
    (hr' : IsAuxiliaryCocycle U (parity_index d u) r') :
    auxiliaryThirdTwo hχ hr = auxiliaryThirdTwo hχ hr' ↔
      auxiliaryCharacter hr = auxiliaryCharacter hr' := by
  constructor
  · intro h
    apply ContinuousMonoidHom.ext
    intro y
    have he := DFunLike.congr_fun h y
    rw [auxiliaryThirdTwo_apply, auxiliaryThirdTwo_apply] at he
    exact inv_injective (mul_left_cancel he)
  · intro h
    apply ContinuousMonoidHom.ext
    intro y
    rw [auxiliaryThirdTwo_apply, auxiliaryThirdTwo_apply, h]

end Langlands.Endoscopy.Cover.EndoscopicSL2
