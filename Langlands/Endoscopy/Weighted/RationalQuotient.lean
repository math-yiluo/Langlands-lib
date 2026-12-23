import Langlands.Endoscopy.Weighted.RegularQuotientJet
import Langlands.Ngo.ToralTransport

/-! # Twisted rationality on the Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {D : BasedDatum} {S : Set D.I} {Γ : Type*} [Group Γ]
  {ρ : Γ →* D.datum.Aut} {δ : Γ →* P.Aut}

/-- The two actions agree on characters up to a Levi Weyl element for each group element. -/
def LeviQuotientChart.MatchesAction (C : LeviQuotientChart D S P)
    (ρ : Γ →* D.datum.Aut) (δ : Γ →* P.Aut) : Prop :=
  ∀ γ, ∃ w : leviWeyl D S, ∀ χ, (δ γ).weightEquiv (C.weight χ) =
    C.weight (w.val ((ρ γ).weightEquiv χ))

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {k : Type*} [Field k] [Algebra k (SeparableClosure F)]

local notation "Ω" => SeparableClosure F

/-- The invariant evaluation intertwines the action on functions and the Galois action. -/
def RationalQuotient (π : UnramifiedQuotient F Γ) (δ : Γ →* P.Aut)
    (a : toralInvariants k P →ₐ[k] Ω) : Prop :=
  ∀ (τ : Gal(Ω/F)) f, a (invariantTransport k P (δ (π.proj τ)) f) = τ (a f)

namespace LeviQuotientChart
variable {C : LeviQuotientChart D S P} [Algebra k F] [IsScalarTower k F (SeparableClosure F)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Finite Γ] in
theorem point_change (hC : C.MatchesAction ρ δ) (γ : Γ) (τ : Gal(Ω/F))
    (X : ToralPoint D Ω) (f : toralInvariants k P) :
    C.point k (changePoint (ρ γ).weightEquiv (galoisValues τ) X)
      (invariantTransport k P (δ γ) f) = τ (C.point k X f) := by
  obtain ⟨w, hw⟩ := hC γ
  let r := (ρ γ).weightEquiv
  let s := galoisValues τ
  let r' := w.val * r
  have he : C.point k (changePoint r s X) = C.point k (changePoint r' s X) := by
    apply C.point_eq
    apply toralOrbit_twist
    simp [r']
  rw [he]
  have h : (C.lift k (changePoint r' s X)).comp (Ngo.toralTransport k P (δ γ)) =
      (τ.restrictScalars k).toAlgHom.comp (C.lift k X) := by
    apply toralAlgHom_ext
    intro u
    obtain ⟨χ, rfl⟩ := C.weight.surjective u
    rw [AlgHom.comp_apply, Ngo.toralTransport_linear, hw, lift_linear,
      AlgHom.comp_apply, lift_linear]
    exact congrArg (fun z => τ (X z)) (r'.symm_apply_apply χ)
  exact DFunLike.congr_fun h f.val

theorem rational_of_parameter (hC : C.MatchesAction ρ δ) {b : RegularParameter π ρ S}
    {X : ToralPoint D Ω} (hx : toralOrbit S X = b.val) : RationalQuotient π δ (C.point k X) := by
  intro τ f
  have h := point_change hC (π.proj τ) τ X f
  rwa [C.point_eq k ((b.property.2 τ X hx).trans hx.symm)] at h

variable [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
  [Module.Free ℤ V] [Module.Finite ℤ V] [P.IsReduced]
  {B : P.Base} {a : toralInvariants k P →ₐ[k] (SeparableClosure F)}

theorem fixed_of_rational (hC : C.MatchesAction ρ δ) (hk : GoodCharacteristic k B)
    (ha : RationalQuotient π δ a) (hd : a (rootDiscriminant k P) ≠ 0)
    {Y : ToralPoint D Ω} (hy : C.point k Y = a) (τ : Gal(Ω/F)) :
    (toralOrbit S Y).IsFixedBy (ρ (π.proj τ)).weightEquiv (galoisValues τ) := by
  intro Z hz
  have he := (C.point_eq k hz).trans hy
  refine C.orbit_eq hk hd ?_ hy
  apply AlgHom.ext
  intro f
  let d := δ (π.proj τ)
  let g := invariantTransport k P d⁻¹ f
  have hg : invariantTransport k P (δ (π.proj τ)) g = f := by
    change (invariantTransport k P d * invariantTransport k P d⁻¹) f = f
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hg, point_change hC, he, ha τ]

/-- A regular vector over a rational quotient point determines a rational regular parameter. -/
def parameter (hC : C.MatchesAction ρ δ) (hk : GoodCharacteristic k B)
    (ha : RationalQuotient π δ a) {Y : ToralPoint D Ω} (hy : C.point k Y = a)
    (hr : ToralRegular Y) : RegularParameter π ρ S :=
  ⟨toralOrbit S Y, ⟨Y, rfl, hr⟩, fixed_of_rational hC hk ha
    (by rw [← hy, point_discriminant]; exact ToralPoint.leviProduct_ne_zero hr) hy⟩

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
