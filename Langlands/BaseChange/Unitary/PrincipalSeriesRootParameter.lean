import Langlands.BaseChange.Unitary.PrincipalSeriesReducedStep

/-!
# Parametrizing a rank-one intertwining radical by a coordinate

Let `B` be Borel data with `U ∩ Ū = 1` and let `s` be a Weyl representative. Let `E : L → G`
be a continuous map from an additive group into the intertwining radical `U_s = U ∩ s Ū s⁻¹`
turning addition into multiplication, and let `κ : G → L` be a continuous coordinate with
`κ(E a) = a`, additive on `U`, whose kernel on `U` consists of the `u` with `s⁻¹ u s ∈ U`.
Then every `u ∈ U_s` equals `E(κ u)`: the element `E(κ u)⁻¹ u` of `U_s` has coordinate zero, so
its conjugate by `s⁻¹` lies in `U ∩ Ū = 1`. Hence `E` is a homeomorphism `L ≃ U_s`
(`BorelData.paramEquiv`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries

namespace BorelData

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : BorelData G}
  {L : Type v} [AddCommGroup L] [TopologicalSpace L]
  (s : B.WeylRepresentative) (E : L → G)
  (hEmem : ∀ a, E a ∈ B.intertwiningRadical s) (hEadd : ∀ a b, E (a + b) = E a * E b)
  (κ : G → L) (hκe : ∀ a, κ (E a) = a)
  (hκmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, κ (u * v) = κ u + κ v)
  (hκker : ∀ u ∈ B.borel.U, κ u = 0 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
  (hbot : B.borel.U ⊓ B.opposite = ⊥)

omit [IsTopologicalGroup G] in
theorem mem_intertwiningRadical_iff' (g : G) :
    g ∈ B.intertwiningRadical s ↔
      g ∈ B.borel.U ∧ (s.element : G)⁻¹ * g * s.element ∈ B.opposite := by
  change g ∈ B.borel.U ∧ (MulAut.conj (s.element : G)⁻¹) g ∈ B.opposite ↔ _
  rw [MulAut.conj_apply, inv_inv]

include hEmem hEadd hκe hκmul hκker hbot in
omit [IsTopologicalGroup G] [TopologicalSpace L] in
/-- Every element of the intertwining radical is the parameter of its coordinate. -/
theorem param_coordinate {u : G} (hu : u ∈ B.intertwiningRadical s) : E (κ u) = u := by
  have hE0 : E 0 = 1 := by
    have h := hEadd 0 0
    rw [add_zero] at h
    exact (mul_eq_left.mp h.symm)
  have hEU : E (κ u) ∈ B.borel.U := (hEmem (κ u)).1
  have hEinv : (E (κ u))⁻¹ = E (-κ u) := by
    rw [inv_eq_iff_mul_eq_one, ← hEadd, add_neg_cancel, hE0]
  set u' := (E (κ u))⁻¹ * u with hu'
  have hu'mem : u' ∈ B.intertwiningRadical s :=
    (B.intertwiningRadical s).mul_mem ((B.intertwiningRadical s).inv_mem (hEmem _)) hu
  have hu'U : u' ∈ B.borel.U := hu'mem.1
  have hκu' : κ u' = 0 := by
    rw [hu', hκmul _ (B.borel.U.inv_mem hEU) _ hu.1, hEinv, hκe, neg_add_cancel]
  have hconjU := (hκker u' hu'U).mp hκu'
  have hconjop := ((mem_intertwiningRadical_iff' s u').mp hu'mem).2
  have hbot' : (s.element : G)⁻¹ * u' * s.element ∈ B.borel.U ⊓ B.opposite :=
    ⟨hconjU, hconjop⟩
  rw [hbot, Subgroup.mem_bot] at hbot'
  have h1 : u' = 1 := by
    have : u' = (s.element : G) * ((s.element : G)⁻¹ * u' * s.element) *
        (s.element : G)⁻¹ := by group
    rw [this, hbot', mul_one, mul_inv_cancel]
  rw [hu', inv_mul_eq_one] at h1
  exact h1

include hEmem hEadd hκe hκmul hκker hbot in
/-- **The parametrization of a rank-one intertwining radical.** -/
def paramEquiv (hE : Continuous E) (hκc : Continuous κ) : L ≃ₜ B.intertwiningRadical s where
  toFun a := ⟨E a, hEmem a⟩
  invFun u := κ u
  left_inv a := hκe a
  right_inv u := Subtype.ext (param_coordinate s E hEmem hEadd κ hκe hκmul hκker hbot u.2)
  continuous_toFun := hE.subtype_mk _
  continuous_invFun := hκc.comp continuous_subtype_val

theorem paramEquiv_apply (hE : Continuous E) (hκc : Continuous κ) (a : L) :
    ((paramEquiv s E hEmem hEadd κ hκe hκmul hκker hbot hE hκc a :
      B.intertwiningRadical s) : G) = E a := rfl

theorem paramEquiv_add (hE : Continuous E) (hκc : Continuous κ) (a b : L) :
    paramEquiv s E hEmem hEadd κ hκe hκmul hκker hbot hE hκc (a + b) =
      paramEquiv s E hEmem hEadd κ hκe hκmul hκker hbot hE hκc a *
        paramEquiv s E hEmem hEadd κ hκe hκmul hκker hbot hE hκc b :=
  Subtype.ext (hEadd a b)

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
