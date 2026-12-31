import Langlands.Stabilization.Geometric.Descent.ParameterTorus
import Langlands.Stabilization.Singular.RelativeCentre

/-! # Projection of parameter classes to characters of the relative lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.Endoscopy.LocalDuality
open Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter.Relative

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "p" => fundamentalGroupMap F K I G hI hG i
local notation "f" => dualCentreMap hI hG i
local notation "R" => Subrepresentation.toSubmodule (relativeCharacters hI hG i)

/-- Write a complex point of the centre multiplicatively. -/
def character (b : dualCentreRep hI) : Multiplicative (fundamentalGroup F I K hI) →* ℂˣ :=
  (asLin (centreAction hI) b).toAddMonoidHom.toMultiplicativeLeft

/-- Restrict a character to the kernel of the map on fundamental groups. -/
def restriction : dualCentreRep hI →+ Additive (Multiplicative R →* ℂˣ) where
  toFun b := Additive.ofMul (Singular.project hI hG i (character hI b))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ambient_le_ker : ambient f ≤ (restriction hI hG i).ker := by
  rintro _ ⟨a, rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  apply congrArg Additive.ofMul
  apply MonoidHom.ext
  intro x
  change (asLin (centreAction hG) a (p x.toAdd.val)).toMul = 1
  rw [LinearMap.mem_ker.mp x.toAdd.property, map_zero]
  rfl

variable (hs : Function.Surjective (fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i))

include hs in
theorem ker_restriction : (restriction hI hG i).ker = ambient f := by
  refine le_antisymm ?_ (ambient_le_ker hI hG i)
  intro b hb
  have h : LinearMap.ker p ≤ LinearMap.ker (asLin (centreAction hI) b) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact congrArg (fun z : Additive (Multiplicative R →* ℂˣ) =>
      Additive.ofMul (z.toMul (ofAdd ⟨x, hx⟩))) (AddMonoidHom.mem_ker.mp hb)
  let a := (p).liftOfSurjective hs ⟨asLin (centreAction hI) b, h⟩
  refine ⟨ofLin (centreAction hG) a, ?_⟩
  apply asLin_injective (centreAction hI)
  apply LinearMap.ext
  intro x
  exact LinearMap.equivOfSurjective_apply hs h

private def descend {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (N : AddSubgroup X) (u : X →+ Y) (h : N ≤ u.ker) : X ⧸ N →+ Y :=
  QuotientAddGroup.lift N u h

private theorem descend_inj {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (N : AddSubgroup X) (u : X →+ Y) (h : N ≤ u.ker) (e : u.ker = N) :
    Function.Injective (descend N u h) :=
  (QuotientAddGroup.injective_lift_iff N u h).mpr e.symm

/-- The geometric projection on the quotient by the ambient centre. -/
def projectClass : (dualCentreRep hI ⧸ ambient f) →+ Additive (Multiplicative R →* ℂˣ) :=
  descend (X := dualCentreRep hI) (Y := Additive (Multiplicative R →* ℂˣ))
    (ambient f) (restriction hI hG i) (ambient_le_ker hI hG i)

@[simp] theorem projectClass_quotient (b : dualCentreRep hI) :
    (projectClass hI hG i (quotient f b)).toMul = Singular.project hI hG i (character hI b) := rfl

set_option maxHeartbeats 500000 in
include hs in
theorem projectClass_injective : Function.Injective (projectClass hI hG i) := by
  unfold projectClass
  exact descend_inj (X := dualCentreRep hI) (Y := Additive (Multiplicative R →* ℂˣ))
    (ambient f) (restriction hI hG i) (ambient_le_ker hI hG i)
    (ker_restriction hI hG i hs)

include hs in
theorem map_injective : Function.Injective (f).hom :=
  dual_injective (centreAction hI) (centreAction hG) p (piMap_galois hI hG i) hs

omit [NumberField F] in
theorem character_fixed_iff {Δ : Type} [Group Δ] (d : Δ →* Γ) (b : dualCentreRep hI) :
    character hI b ∈ fixedDual ((centreAction hI).comp d) ↔
      ∀ g, (dualCentreRep hI).ρ (d g) b = b := by
  constructor
  · intro h g
    apply asLin_injective (centreAction hI)
    apply LinearMap.ext
    intro x
    change asLin (centreAction hI) b (centreAction hI (d g)⁻¹ x) = _
    rw [← map_inv]
    exact congrArg Additive.ofMul (h g⁻¹ x)
  · intro h g x
    have e := h g⁻¹
    rw [map_inv] at e
    have a := congrArg (fun z => asLin (centreAction hI) z x) e
    change asLin (centreAction hI) b (centreAction hI (d g)⁻¹⁻¹ x) = _ at a
    rw [inv_inv] at a
    exact congrArg Additive.toMul a

theorem restriction_act (b : dualCentreRep hI) (g : Γ) (x : R) :
    (restriction hI hG i ((dualCentreRep hI).ρ g b)).toMul (ofAdd x) =
      (restriction hI hG i b).toMul (ofAdd (relativeAction hI hG i g⁻¹ x)) := rfl

include hs in
theorem projectClass_fixed_iff (b : dualCentreRep hI) :
    (projectClass hI hG i (quotient f b)).toMul ∈ fixedDual (relativeAction hI hG i) ↔
      ∀ g : Γ, quotient f ((dualCentreRep hI).ρ g b) = quotient f b := by
  constructor
  · intro h g
    apply projectClass_injective hI hG i hs
    apply congrArg Additive.ofMul
    apply MonoidHom.ext
    intro x
    exact (restriction_act hI hG i b g x.toAdd).trans (h g⁻¹ x.toAdd)
  · intro h g x
    have e := congrArg (fun z => (projectClass hI hG i z).toMul (ofAdd x)) (h g⁻¹)
    change (restriction hI hG i ((dualCentreRep hI).ρ g⁻¹ b)).toMul (ofAdd x) = _ at e
    rw [restriction_act, inv_inv] at e
    exact e

end Langlands.Stabilization.Geometric.Descent.Parameter.Relative
