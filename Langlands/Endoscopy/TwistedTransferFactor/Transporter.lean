import Langlands.Endoscopy.SimultaneousTransfer.TorusRestriction
import Langlands.Endoscopy.TransferFactor.TorusTransporter

/-! # Lifts of twisted transporters in the simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer GaloisPointComparison TransferFactor

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Geometric points in the affine point notation used for Galois cohomology. -/
abbrev BarPoints (G : GroupScheme (Spec (CommRingCat.of F))) :=
  affinePoints G (CommAlgCat.of F (AlgebraicClosure F))

local notation "K" => AlgebraicClosure F
local notation "R" => CommAlgCat.of F K

/-- A maximal torus containing the twisted centralizer and carrying the restricted action,
with a choice of simply connected cover of the derived group. -/
structure SourceTorus (α : G ≅ G) (p : rationalPoints G) where
  A : AlgebraicFundamentalGroup.Choice F G
  f : A.torus ⟶ A.torus
  square : CommGroupScheme.groupHom f ≫ A.inclusion = A.inclusion ≫ (adjointAt α p).hom
  fixed : endomorphismFixedSubgroup (adjointAt α p).hom ≤ SubgroupFunctor.range A.inclusion

/-- Affine coordinates of `h⁻¹ p α(h) = q`, with the torsor point `p` on the right cancelled. -/
def Carries (α : G ≅ G) (p q : rationalPoints G) (h : BarPoints G) : Prop :=
  h⁻¹ * affinePointsTarget G (adjointAt α p).hom R h =
    baseChangeCoeffEquiv F K G (rationalExtend F K G (q * p⁻¹))

namespace SourceTorus

variable {α : G ≅ G} {p : rationalPoints G} (B : SourceTorus α p)

abbrev T := BarPoints B.A.torus.toGrp
abbrev Tsc := BarPoints B.A.scTorus.toGrp
abbrev act : B.T →* B.T := affinePointsTarget _ (CommGroupScheme.groupHom B.f) R
abbrev π : B.Tsc →* B.T := affinePointsTarget _ (CommGroupScheme.groupHom B.A.scToTorus) R

/-- The torus factor is on the left. Central factors suffice for existence. -/
def liftPoint (g : BarPoints B.A.cover) (t : B.T) : BarPoints G :=
  torusPoints F K B.A t * coverPoints F K B.A g

end SourceTorus

/-- Existence of torus coordinates and central lifts, and comparison of any two lifts,
including when the torus factors need not be central. -/
def TransporterStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (α : G ≅ G) (p : rationalPoints G),
    (IsConnectedReductive G → FiniteGeometricOuterOrder α → RegularModel α p →
      Nonempty (SourceTorus α p)) ∧
    (∀ q h, Carries α p q (baseChangeCoeffEquiv F (AlgebraicClosure F) G h) ↔
      (StableRepresentatives.twistK α).conj h (rationalExtend F (AlgebraicClosure F) G p) =
        rationalExtend F (AlgebraicClosure F) G q) ∧
    ∀ B : SourceTorus α p,
      (∀ h : BarPoints G, ∃ g t, h = B.liftPoint g t ∧
        torusPoints F (AlgebraicClosure F) B.A t ∈ (center G).carrier _) ∧
      ∀ q g t g' t', Carries α p q (B.liftPoint g t) → Carries α p q (B.liftPoint g' t') →
        ∃! u : B.Tsc, scTorusPoints F (AlgebraicClosure F) B.A u = g' * g⁻¹ ∧
          B.act (t' * B.π u * t⁻¹) = t' * B.π u * t⁻¹

end Langlands.Endoscopy.TwistedTransferFactor
