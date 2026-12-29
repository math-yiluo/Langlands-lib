import Langlands.Endoscopy.TwistedTransferFactor.GeometricLift
import Langlands.GroupScheme.ZExtension
import Mathlib.Algebra.GroupWithZero.Action.Prod

/-! # The pullback torus for the geometric invariant with a z-pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
  {z : ZExtension H} {L : StableTorus C α}
local notation "K" => AlgebraicClosure F
local notation "R₀" => CommAlgCat.of F K

abbrev zProject (z : ZExtension H) : BarPoints z.H →* BarPoints H :=
  affinePointsTarget _ z.p R₀

/-- A norm onto a maximal torus of the endoscopic group and its preimage
maximal torus in the z-extension. -/
structure AuxiliaryTorus (z : ZExtension H) (L : StableTorus C α) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ H
  maximal : IsMaximalTorus i
  Y : CommGroupScheme (Spec (CommRingCat.of F))
  j : Y.toGrp ⟶ z.H
  maximalUp : IsMaximalTorus j
  N : L.T ⟶ T
  onto : Function.Surjective (affinePointsTarget _ (CommGroupScheme.groupHom N) R₀)
  kernel : ∀ t : L.points, affinePointsTarget _ (CommGroupScheme.groupHom N) R₀ t = 1 ↔
    ∃ b, t = b / L.act b
  preimage : ∀ y : BarPoints z.H, y ∈ (affinePointsTarget _ j R₀).range ↔
    zProject z y ∈ (affinePointsTarget _ i R₀).range

namespace AuxiliaryTorus
variable (P : AuxiliaryTorus z L)

abbrev norm : L.points →* BarPoints H :=
  (affinePointsTarget _ P.i R₀).comp (affinePointsTarget _ (CommGroupScheme.groupHom P.N) R₀)
abbrev incl : BarPoints P.Y.toGrp →* BarPoints z.H := affinePointsTarget _ P.j R₀

def fiber : Subgroup (L.points × BarPoints P.Y.toGrp) where
  carrier := {x | P.norm x.1 = zProject z (P.incl x.2)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change P.norm x.1 = zProject z (P.incl x.2) at hx
    change P.norm y.1 = zProject z (P.incl y.2) at hy
    change P.norm (x.1 * y.1) = zProject z (P.incl (x.2 * y.2))
    rw [map_mul, map_mul, map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change P.norm x.1 = zProject z (P.incl x.2) at hx
    change P.norm x.1⁻¹ = zProject z (P.incl x.2⁻¹)
    rw [map_inv, map_inv, map_inv, hx]

abbrev points := ↥P.fiber
abbrev base : P.points →* L.points := (MonoidHom.fst _ _).comp P.fiber.subtype
abbrev up : P.points →* BarPoints z.H :=
  P.incl.comp ((MonoidHom.snd _ _).comp P.fiber.subtype)

theorem norm_smul (σ : GaloisSide F) (t : L.points) : P.norm (σ • t) = σ • P.norm t := by
  unfold norm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, bar_map_smul, bar_map_smul]

instance : MulDistribMulAction (GaloisSide F) P.points where
  smul σ x := ⟨σ • x.val, by
    change P.norm (σ • x.val.1) = zProject z (P.incl (σ • x.val.2))
    have h : P.norm x.val.1 = zProject z (P.incl x.val.2) := x.property
    rw [P.norm_smul, h, bar_map_smul P.j, bar_map_smul z.p]⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.val)
  smul_one σ := Subtype.ext (smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

/-- The twisted map from the original torus, with trivial auxiliary coordinate. -/
def oneSub : L.points →* P.points where
  toFun t := ⟨(t / L.act t, 1), by
    change P.norm (t / L.act t) = zProject z (P.incl 1)
    rw [map_one, map_one, norm, MonoidHom.comp_apply, (P.kernel _).mpr ⟨t,rfl⟩, map_one]⟩
  map_one' := Subtype.ext (Prod.ext (by change (1 : L.points) / L.act 1 = 1; simp) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (by
    change x * y / L.act (x * y) = x / L.act x * (y / L.act y)
    rw [map_mul, div_mul_div_comm]) (one_mul _).symm)

abbrev diff := P.oneSub.comp L.π

def twist : P.points →* P.points := MonoidHom.id _ / (P.oneSub.comp P.base)

end AuxiliaryTorus

/-- The pullback on geometric points, the lifted twist, and the factorization
of its difference through the original torus. -/
def AuxiliaryTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
    {z : ZExtension H} {L : StableTorus C α} (P : AuxiliaryTorus z L),
    (∀ (t : L.points) (y : BarPoints z.H), P.norm t = zProject z y →
      ∃! x : P.points, P.base x = t ∧ P.up x = y) ∧
    Function.Surjective P.base ∧ Function.Bijective P.twist ∧
    (∀ x, P.base (P.twist x) = L.act (P.base x) ∧ P.up (P.twist x) = P.up x) ∧
    (∀ x, P.base x = 1 → P.twist x = x) ∧
    (∀ (σ : GaloisSide F) x, P.oneSub (σ • x) = σ • P.oneSub x) ∧
    (∀ x, P.oneSub (P.base x) = x / P.twist x) ∧
    (∀ (x : P.points) (v : L.sc) (σ : GaloisSide F), σ • P.up x = P.up x →
      L.diff v = P.base x / (σ • P.base x) → P.diff v = x / (σ • x))

end Langlands.Endoscopy.TwistedTransferFactor
