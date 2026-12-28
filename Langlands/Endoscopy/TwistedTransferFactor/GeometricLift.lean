import Langlands.Endoscopy.TwistedTransferFactor.SourceInvariant

/-! # The geometric cochain at one twisted match -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
local notation "K" => AlgebraicClosure F
local notation "R" => CommAlgCat.of F K
local notation "θ" => affinePointsTarget G α.hom R

/-- Coboundary of a lift in the simply connected cover, in the indicated order. -/
def liftDefect {H : GroupScheme (Spec (CommRingCat.of F))} (a : GaloisSide F → BarPoints H)
    (σ τ : GaloisSide F) : BarPoints H := a σ * (σ • a τ) * (a (σ * τ))⁻¹

/-- A lift of inner twisting data on geometric points. Only its regularity and
central defect are required here. -/
structure InnerSection (C : AlgebraicFundamentalGroup.Choice F G) where
  a : GaloisSide F → BarPoints C.cover
  locallyConstant : IsLocallyConstant a
  central : ∀ σ τ, liftDefect a σ τ ∈ Subgroup.center (BarPoints C.cover)

/-- A stable maximal torus with the same derived cover as the inner section. -/
structure StableTorus (C : AlgebraicFundamentalGroup.Choice F G) (α : G ≅ G) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G
  maximal : IsMaximalTorus i
  f : T ≅ T
  square : CommGroupScheme.groupHom f.hom ≫ i = i ≫ α.hom

namespace StableTorus
variable (B : StableTorus C α)

def A : AlgebraicFundamentalGroup.Choice F G :=
  { C with torus := B.T, inclusion := B.i, isMaximal := B.maximal }

abbrev points := BarPoints B.T.toGrp
abbrev sc := BarPoints B.A.scTorus.toGrp
abbrev incl : B.points →* BarPoints G := torusPoints F K B.A
abbrev j : B.sc →* BarPoints C.cover := scTorusPoints F K B.A
abbrev π : B.sc →* B.points := affinePointsTarget _ (CommGroupScheme.groupHom B.A.scToTorus) R
abbrev act : B.points →* B.points := affinePointsTarget _ (CommGroupScheme.groupHom B.f.hom) R

def diff : B.sc →* B.points := (MonoidHom.id _ / B.act).comp B.π

def Equivalent (t t' : B.points) : Prop := ∃ z, t * B.act z = t' * z

def transport (g : BarPoints C.cover) (x : BarPoints G) : BarPoints G :=
  coverPoints F K C g * x * (θ (coverPoints F K C g))⁻¹

end StableTorus

/-- The image of a twisted element in the stable torus. The descent equation on
`x` is the inner twisting relation. The torus coordinate is rational modulo the twist. -/
structure GeometricLift (U : InnerSection C) (B : StableTorus C α) where
  x : BarPoints G
  descent : ∀ σ, σ • x = StableTorus.transport (α := α) (C := C) (U.a σ)⁻¹ x
  g : BarPoints C.cover
  t : B.points
  image : StableTorus.transport (α := α) (C := C) g x = B.incl t
  regular : ∀ h : BarPoints G, h * B.incl t * (θ h)⁻¹ = B.incl t → h ∈ B.incl.range
  rational : ∀ σ : GaloisSide F, B.Equivalent t (σ • t)

/-- The cochain before restriction to the preimage torus. -/
def GeometricLift.cochain {U : InnerSection C} {B : StableTorus C α} (D : GeometricLift U B)
    (σ : GaloisSide F) : BarPoints C.cover := D.g * U.a σ * (σ • D.g)⁻¹

/-- The geometric lift belongs to the simply connected torus. Its coboundary is the
common central defect, and changing the conjugator gives a total boundary. -/
def GeometricLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
    {U : InnerSection C} {B : StableTorus C α} (D : GeometricLift U B),
    (∃! v : GaloisSide F → B.sc, ∀ σ, B.j (v σ) = D.cochain σ) ∧
    ∀ v : GaloisSide F → B.sc, (∀ σ, B.j (v σ) = D.cochain σ) →
      IsLocallyConstant v ∧
      (∀ σ τ, B.j (liftDefect v σ τ) = liftDefect U.a σ τ) ∧
      (∀ σ, B.diff (v σ) = D.t / (σ • D.t)) ∧
      ∀ (g' : BarPoints C.cover) (t' : B.points),
        StableTorus.transport (α := α) (C := C) g' D.x = B.incl t' → B.Equivalent D.t t' →
        (∃! z, B.j z = g' * D.g⁻¹) ∧
        ∀ z, B.j z = g' * D.g⁻¹ → t' = B.diff z * D.t ∧
          ∀ σ, B.j (z * v σ * (σ • z)⁻¹) = g' * U.a σ * (σ • g')⁻¹

end Langlands.Endoscopy.TwistedTransferFactor
