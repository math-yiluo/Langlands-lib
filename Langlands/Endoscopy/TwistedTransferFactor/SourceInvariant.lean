import Langlands.Endoscopy.TwistedTransferFactor.Transporter
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

/-! # The source invariant in twisted conjugacy -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer GaloisPointComparison TransferFactor Principal

universe u
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}

local notation "K" => AlgebraicClosure F
local notation "R" => CommAlgCat.of F K

/-- Galois equivariance on the geometric points of a group scheme. -/
theorem bar_map_smul (f : G ⟶ H) (σ : GaloisSide F) (x : BarPoints G) :
    affinePointsTarget G f R (σ • x) = σ • affinePointsTarget G f R x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

abbrev barPoint (x : rationalPoints G) : BarPoints G :=
  baseChangeCoeffEquiv F K G (rationalExtend F K G x)

namespace SourceTorus
variable (B : SourceTorus α p)

/-- The point map `1 - θₚ`. -/
def difference : B.T →* B.T := MonoidHom.id _ / B.act

/-- Geometric points of the image torus. -/
abbrev V := B.difference.range

abbrev toV : B.T →* B.V := B.difference.rangeRestrict

theorem difference_smul (σ : GaloisSide F) (t : B.T) :
    B.difference (σ • t) = σ • B.difference t := by
  change (σ • t) / B.act (σ • t) = σ • (t / B.act t)
  rw [bar_map_smul, smul_div']

private def onV (σ : GaloisSide F) (v : B.V) : B.V :=
  ⟨σ • v.val, by obtain ⟨t, ht⟩ := v.property; exact ⟨σ • t, (B.difference_smul σ t).trans
    (congrArg (σ • ·) ht)⟩⟩

/-- Restricted Galois action on the image torus. -/
def actionV : GaloisSide F →* MulAut B.V where
  toFun σ :=
    { toFun := B.onV σ
      invFun := B.onV σ⁻¹
      left_inv := fun v => Subtype.ext (inv_smul_smul σ v.val)
      right_inv := fun v => Subtype.ext (smul_inv_smul σ v.val)
      map_mul' := fun v w => Subtype.ext (smul_mul' σ v.val w.val) }
  map_one' := MulEquiv.ext fun v => Subtype.ext (one_smul (GaloisSide F) v.val)
  map_mul' σ τ := MulEquiv.ext fun v => Subtype.ext (mul_smul σ τ v.val)

/-- The abelianization complex on geometric points. -/
def abelian : TorusComplex (GaloisSide F) B.Tsc B.T where
  act₀ := MulDistribMulAction.toMulAut _ _
  act₁ := MulDistribMulAction.toMulAut _ _
  d := B.π
  equivariant := bar_map_smul _
  regular := IsLocallyConstant

/-- Complex for the stable source invariant. -/
def twisted : TorusComplex (GaloisSide F) B.Tsc B.V where
  act₀ := B.abelian.act₀
  act₁ := B.actionV
  d := B.toV.comp B.π
  equivariant σ t := Subtype.ext (by
    change B.difference (B.π (σ • t)) = σ • B.difference (B.π t)
    rw [bar_map_smul, difference_smul])
  regular := IsLocallyConstant

/-- Map (5.1.4) of Kottwitz and Shelstad. -/
def project : B.abelian.Map B.twisted where
  f₀ := MonoidHom.id _
  f₁ := B.toV
  eq₀ _ _ := rfl
  eq₁ σ t := Subtype.ext (B.difference_smul σ t)
  comm _ := rfl
  regular _ h := h

/-- The two coordinates for the relative invariant, without a cycle hypothesis. -/
def IsInv (q : rationalPoints G) (z : (GaloisSide F → B.Tsc) × B.V) : Prop :=
  ∃ g t, Carries α p q (B.liftPoint g t) ∧
    (∀ σ, scTorusPoints F K B.A (z.1 σ) = (σ • g) * g⁻¹) ∧ z.2 = B.toV t⁻¹

/-- Coordinates for the abelianization of a rational point as in (5.1.3). -/
def IsAb (h : rationalPoints G) (x : (GaloisSide F → B.Tsc) × B.T) : Prop :=
  ∃ g, barPoint h = coverPoints F K B.A g * torusPoints F K B.A x.2 ∧
    ∀ σ, scTorusPoints F K B.A (x.1 σ) = (σ • g)⁻¹ * g

end SourceTorus

/-- Existence and independence modulo total boundaries, and comparison with the
abelianization of the inverse rational conjugator. -/
def SourceInvariantStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G} {p : rationalPoints G} (B : SourceTorus α p),
    (∀ q, geometricConjugate α p q ↔ ∃ z, B.IsInv q z) ∧
    (∀ q z, B.IsInv q z → B.twisted.IsCycle z ∧
      ∀ z', B.IsInv q z' → ∃ u, z' = z * B.twisted.boundary u) ∧
    ∀ h, (∃ x, B.IsAb h⁻¹ x) ∧ ∀ x, B.IsAb h⁻¹ x → B.abelian.IsCycle x ∧
      B.IsInv ((rationalTwist α).conj h p) (B.project.push x)

end Langlands.Endoscopy.TwistedTransferFactor
