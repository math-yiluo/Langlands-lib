import Langlands.Endoscopy.TwistedTransferFactor.SourceInvariant
import Langlands.Endoscopy.TwistedTransferFactor.GeometricDatum

/-! # The dual cycle of the twisted source and its abelian pullback -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace SourceTorus

section Action
variable {W Γ M : Type*} [Group W] [Group Γ] [AddCommGroup M] (q : W →* Γ)
  (ρ : Representation ℤ Γ M)

private theorem comp_act (x y : W) (t : Points M) :
    dualAct q ρ (x * y) t = dualAct q ρ x (dualAct q ρ y t) := by
  ext z
  simp only [dualAct, map_mul, mul_inv_rev]
  rfl

private theorem one_act (t : Points M) : dualAct q ρ 1 t = t := by
  ext z
  simp only [dualAct, map_one, inv_one]
  rfl

/-- Contragredient action on complex points of a dual torus. -/
def onDual : W →* MulAut (Points M) where
  toFun w :=
    { toFun := dualAct q ρ w
      invFun := dualAct q ρ w⁻¹
      left_inv := fun t => by rw [← comp_act, inv_mul_cancel, one_act]
      right_inv := fun t => by rw [← comp_act, mul_inv_cancel, one_act]
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext (one_act q ρ)
  map_mul' w v := MulEquiv.ext (comp_act q ρ w v)

end Action

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} (B : SourceTorus α p)

local notation "K" => AlgebraicClosure F

abbrev dualT := Points (B.A.lattice K)
abbrev dualSc := Points (B.A.scLattice K)
abbrev res : B.dualT →* B.dualSc := pull (B.A.corootMap K)

/-- The image of the dual of `1 - θₚ` in the ambient dual torus. -/
def dualDifference : B.dualT →* B.dualT :=
  MonoidHom.id _ / pull (cocharacterMap F K B.f).toIntLinearMap

abbrev dualV := B.dualDifference.range

/-- Restriction of a complex character of the fundamental group to the chosen presentation. -/
def central : Points (fundamentalGroup F G K B.A.isCover.isConnectedReductive) →* B.dualT :=
  pull ((B.A.comparison K (chosenChoice F G B.A.isCover.isConnectedReductive)).comp
    (B.A.projection K))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

abbrev onT := onDual (weilProjection F) (torusAction F K B.A.torus)

private theorem dualDifference_act (w : WeilSide F) (s : B.dualT) :
    B.dualDifference (B.onT w s) = B.onT w (B.dualDifference s) := by
  let f := pull (cocharacterMap F K B.f).toIntLinearMap
  change B.onT w s / f (B.onT w s) = B.onT w s / B.onT w (f s)
  apply congrArg (fun x : B.dualT => B.onT w s / x)
  apply MonoidHom.ext
  intro ν
  apply congrArg s
  apply Multiplicative.toAdd.injective
  apply Additive.ofMul.injective
  exact transportCocharacter_naturality (algebraBaseMap F K)
    (galoisBaseMap F K (weilProjection F w)⁻¹) (galoisBaseMap_over F K (weilProjection F w)⁻¹)
    (CommGroupScheme.groupHom B.f) (CommGroupScheme.groupHom ν.toAdd)

private def transportV (w : WeilSide F) (b : B.dualV) : B.dualV :=
  ⟨B.onT w b.val, by
    obtain ⟨s, hs⟩ := b.property
    exact ⟨_, (B.dualDifference_act w s).trans (congrArg (B.onT w) hs)⟩⟩

/-- The Weil action on the dual image torus. -/
def onDualV : WeilSide F →* MulAut B.dualV where
  toFun w :=
    { toFun := B.transportV w
      invFun := B.transportV w⁻¹
      left_inv := fun t => Subtype.ext (by
        change B.onT w⁻¹ (B.onT w t.val) = t.val
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun t => Subtype.ext (by
        change B.onT w (B.onT w⁻¹ t.val) = t.val
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun x y => Subtype.ext (map_mul (B.onT w) x.val y.val) }
  map_one' := MulEquiv.ext fun t => Subtype.ext (by
    change B.onT 1 t.val = t.val
    rw [map_one, MulAut.one_apply])
  map_mul' w v := MulEquiv.ext fun t => Subtype.ext (by
    change B.onT (w * v) t.val = B.onT w (B.onT v t.val)
    rw [map_mul, MulAut.mul_apply])

/-- Dual to the abelianization complex, with continuity in every lattice coordinate. -/
def dualAbelian : TorusComplex (WeilSide F) B.dualT B.dualSc where
  act₀ := B.onT
  act₁ := onDual (weilProjection F) (torusAction F K B.A.scTorus)
  d := B.res
  equivariant w s := by
    apply MonoidHom.ext
    intro ν
    exact congrArg (fun x => s (Multiplicative.ofAdd x))
      (B.A.corootMap_galois K (weilProjection F w)⁻¹ ν.toAdd)
  regular a := ∀ ν, Continuous fun w => a w ν

/-- Dual to the source invariant complex. -/
def dualTwisted : TorusComplex (WeilSide F) B.dualV B.dualSc where
  act₀ := B.onDualV
  act₁ := B.dualAbelian.act₁
  d := B.res.comp B.dualV.subtype
  equivariant w s := B.dualAbelian.equivariant w s.val
  regular b := ∀ ν, Continuous fun w => (b w).val ν

/-- Dual of `project` in the image coordinates of the two dual tori. -/
def pullback : B.dualTwisted.Map B.dualAbelian where
  f₀ := B.dualV.subtype
  f₁ := MonoidHom.id _
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h := h

/-- Equation (5.1.2) after restriction to the dual of the image torus. -/
def Compatible (a : Cochain K (WeilSide F) B.A.isCover.isConnectedReductive)
    (s : B.dualT) (b : WeilSide F → B.dualV) : Prop :=
  ∀ w, (b w).val = s * (B.onT w s)⁻¹ * (B.central (a w))⁻¹

/-- The inverse cocycle and adjoint image of `s`. -/
def kappa (s : B.dualT) (b : WeilSide F → B.dualV) := (b⁻¹, B.res s)

end SourceTorus

/-- The dual cycle and its pullback along the map from abelianization. -/
def SourceParameterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G} {p : rationalPoints G} (B : SourceTorus α p),
    (∀ z, B.res (B.central z) = 1) ∧
    ∀ a, Cocycle (weilProjection F) B.A.isCover.isConnectedReductive a →
      (∀ ν, Continuous fun w => a w ν) →
      B.dualAbelian.IsCycle (B.central ∘ a, 1) ∧
      ∀ s b, B.Compatible a s b → B.dualTwisted.regular b →
        B.dualTwisted.IsCycle (B.kappa s b) ∧
        B.pullback.push (B.kappa s b) = (B.central ∘ a, 1) * B.dualAbelian.boundary s

end Langlands.Endoscopy.TwistedTransferFactor
