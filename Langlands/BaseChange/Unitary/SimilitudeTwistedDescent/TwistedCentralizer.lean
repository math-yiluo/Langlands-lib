import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.BaseChange.RegularLeviNormRepresentative

/-! # The cyclic action and twisted centralizers of Levi norms

Let `D` be an unramified similitude datum over `F`, with cyclic action `θ` on the upper
similitude group `G_L`, and let `P` be a standard Levi shape of the base model with scalar
extension `PL`. This module proves that `θ` is a homeomorphism of `G_L`, and that the twisted
centralizer of an element `δ` of the Levi `M_L`, whose norm is aligned with a regular
semisimple element `γ` of the base Levi (`IsLeviNormOf P γ δ`), lies in `M_L`. -/

noncomputable section

set_option autoImplicit false

open Topology
open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-! ### Continuity of the cyclic action -/

variable [NeZero n]

theorem continuous_action_pow (j : ℕ) : Continuous (D.action ^ j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih =>
    rw [pow_succ']
    exact D.continuous_action.comp ih

/-- The inverse of the cyclic action is a power of it. -/
theorem action_symm_eq_pow (g : D.upper.G) :
    D.action.symm g = (D.action ^ (D.degree - 1)) g := by
  apply D.action.injective
  rw [MulEquiv.apply_symm_apply, ← MulAut.mul_apply, ← pow_succ',
    Nat.sub_add_cancel D.cyclic.pos, D.action_period, MulAut.one_apply]

/-- The cyclic action as an automorphism of topological groups. -/
def actionHomeomorph : D.upper.G ≃ₜ* D.upper.G where
  toMulEquiv := D.action
  continuous_toFun := D.continuous_action
  continuous_invFun := by
    change Continuous D.action.symm
    exact (D.continuous_action_pow (D.degree - 1)).congr fun g => (D.action_symm_eq_pow g).symm

@[simp] theorem actionHomeomorph_apply (g : D.upper.G) : D.actionHomeomorph g = D.action g := rfl

/-! ### Twisted centralizers of Levi norms -/

/-- The cyclic action on the scalar-extended Levi is the restriction of the action. -/
@[simp] theorem leviAction_val (P : StandardLeviShape D.base.unitary)
    (g : D.upper.standardLevi (D.upperLeviShape P)) :
    (D.leviAction P g).val = D.action g.val := rfl

omit [NeZero n] in
/-- Base change maps the base standard Levi into the scalar-extended standard Levi. -/
theorem baseChange_mem_upperLevi (P : StandardLeviShape D.base.unitary)
    {γ : D.base.G} (hγ : γ ∈ D.base.standardLevi P) :
    D.baseChange γ ∈ D.upper.standardLevi (D.upperLeviShape P) := by
  rw [D.upper.mem_standardLevi_iff]
  intro w
  have h := (D.base.mem_standardLevi_iff P γ).mp hγ (D.componentSource w)
  rw [mem_leviSubgroup_iff_offBlock_eq_zero] at h ⊢
  intro i j x y hij
  change D.coefficientExtend (fun k => (D.base.matrixUnit γ).val k _ _) w = 0
  rw [D.coefficientExtend_apply]
  have h0 := h i j x y hij
  change (D.base.matrixUnit γ).val (D.componentSource w) _ _ = 0 at h0
  exact (congrArg (D.componentExtend w) h0).trans (map_zero _)

/-- An element of the twisted centralizer commutes with the norm. -/
theorem commute_norm_of_mem_twistedCentralizer {δ x : D.upper.G}
    (hx : x ∈ twistedCentralizer D.action.toMonoidHom δ) :
    Commute (D.upper.matrixUnit x) (D.upper.matrixUnit (D.norm δ)) := by
  have hX : (D.upper.matrixUnit x)⁻¹ * D.upper.matrixUnit δ *
      D.ambientAction (D.upper.matrixUnit x) = D.upper.matrixUnit δ := by
    have h := congrArg D.upper.matrixUnit hx
    rwa [map_mul, map_mul, map_inv] at h
  have he := orderedNorm_twistedConj D.ambientAction D.degree (D.upper.matrixUnit x)
    (D.upper.matrixUnit δ)
  rw [hX, D.ambientAction_period, ← D.norm_matrixUnit] at he
  exact eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc, MulAut.one_apply] using he)

/-- **The twisted centralizer of a Levi norm lies in the Levi.** If `δ` in the
scalar-extended Levi is aligned with a regular semisimple `γ` of the base Levi, every element
of the twisted centralizer of `δ` in `G_L` lies in the Levi. Such an element `x` commutes
with the norm `N(δ) = h · bc(γ) · h⁻¹`, so `h⁻¹ x h` commutes with the regular block-diagonal
`bc(γ)`, and is block diagonal; so is `h`. -/
theorem mem_upperLevi_of_mem_twistedCentralizer (P : StandardLeviShape D.base.unitary)
    {γ : D.base.standardLevi P} {δ : D.upper.standardLevi (D.upperLeviShape P)}
    (hreg : D.base.IsRegularSemisimple γ.val) (hN : D.IsLeviNormOf P γ δ) {x : D.upper.G}
    (hx : x ∈ twistedCentralizer D.action.toMonoidHom δ.val) :
    x ∈ D.upper.standardLevi (D.upperLeviShape P) := by
  obtain ⟨-, h, hh, hconj⟩ := hN
  let X := D.upper.matrixUnit x
  let B := D.upper.matrixUnit (D.baseChange γ.val)
  have hcomm := D.commute_norm_of_mem_twistedCentralizer hx
  rw [← hconj, MulAut.conj_apply] at hcomm
  have hc : Commute (h⁻¹ * X * h) B := by
    have e := hcomm.eq
    change h⁻¹ * X * h * B = B * (h⁻¹ * X * h)
    calc h⁻¹ * X * h * B = h⁻¹ * (X * (h * B * h⁻¹)) * h := by group
      _ = h⁻¹ * (h * B * h⁻¹ * X) * h := by rw [e]
      _ = B * (h⁻¹ * X * h) := by group
  rw [D.upper.mem_standardLevi_iff]
  intro w
  obtain ⟨m, hm⟩ := (D.upper.mem_standardLevi_iff _ _).mp
    (D.baseChange_mem_upperLevi P γ.property) w
  have hregm : JacquetLanglands.IsRegularSemisimple
      (((D.upperLeviShape P).blocks w).leviEmbedding _ m) := by
    unfold JacquetLanglands.IsRegularSemisimple
    rw [hm]
    exact D.regular_baseChange hreg w
  have hcw : Commute (MulEquiv.piUnits (h⁻¹ * X * h) w)
      (((D.upperLeviShape P).blocks w).leviEmbedding _ m) := by
    rw [hm]
    have e := congrArg (fun u => MulEquiv.piUnits u w) hc.eq
    simp only [map_mul] at e
    exact e
  have h1 := mem_leviSubgroup_of_commute_regular _ hregm hcw
  have hXw : MulEquiv.piUnits X w = MulEquiv.piUnits h w *
      MulEquiv.piUnits (h⁻¹ * X * h) w * (MulEquiv.piUnits h w)⁻¹ := by
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
    group
  change MulEquiv.piUnits X w ∈ _
  rw [hXw]
  exact mul_mem (mul_mem (hh w) h1) (inv_mem (hh w))

/-- The twisted centralizer of a Levi norm is the same in the Levi and in `G_L`. -/
theorem map_twistedCentralizer_leviAction_eq (P : StandardLeviShape D.base.unitary)
    {γ : D.base.standardLevi P} {δ : D.upper.standardLevi (D.upperLeviShape P)}
    (hreg : D.base.IsRegularSemisimple γ.val) (hN : D.IsLeviNormOf P γ δ) :
    (twistedCentralizer (D.leviAction P) δ).map (D.upper.standardLevi (D.upperLeviShape P)).subtype =
      twistedCentralizer D.action.toMonoidHom δ.val := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_twistedCentralizer] at hy
    rw [mem_twistedCentralizer]
    have e := congrArg Subtype.val hy
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, leviAction_val] at e
    exact e
  · intro g hg
    refine ⟨⟨g, D.mem_upperLevi_of_mem_twistedCentralizer P hreg hN hg⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_twistedCentralizer]
    apply Subtype.ext
    have hg' : g⁻¹ * δ.val * D.action g = δ.val := hg
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, leviAction_val] using hg'

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
