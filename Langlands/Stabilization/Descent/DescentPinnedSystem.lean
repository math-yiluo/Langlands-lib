import Langlands.Stabilization.Descent.DescentFoldCovers
import Langlands.Stabilization.Descent.DescentGeometry

/-! # Realizing a signed system on a specified cocharacter lattice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot Endoscopy.Weighted Nonstandard

namespace DescentGeometry.Fold

variable {F : Type} [Field F] [NumberField F] {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {G H : Pinned F} (R : Pairs U) (Y : Submodule ℤ (Adelic.X U))
  (ρ : DescentStrict.Gal F →* (Adelic.X U ≃ₗ[ℤ] Adelic.X U))

/-- A root datum restricted to the intermediate cocharacter lattice `Y`.
The action is required to be locally constant there. -/
structure Invariant : Prop where
  torus : IsTorus U.toGrp
  reduced : Reduced R
  contains : ∀ p ∈ R, p.2 ∈ Y
  stable : ∀ σ y, y ∈ Y → ρ σ y ∈ Y
  continuous : ∀ y ∈ Y, IsLocallyConstant fun σ : Field.absoluteGaloisGroup F => ρ σ y
  acts : ∀ σ p, p ∈ R → ∃ q ∈ R, q.2 = ρ σ p.2 ∧ ∀ y ∈ Y,
    latticePairing (geometric U) q.1 (ρ σ y) = latticePairing (geometric U) p.1 y

/-- A placement extending to the indicated lattice of the full torus. -/
structure Coordinates (P : Placement H U) where
  torus : H.datum.Y ≃ₗ[ℤ] ↥Y
  range_eq : Set.range P.pair = R
  push : ∀ y, (torus y.val).val = P.push y
  eval : ∀ i y, latticePairing (geometric U) (P.root i) (torus y).val = H.datum.datum.root' i y

/-- On the derived cover compare the full action with its chamber correction. -/
def WeylOnCover (P : Placement H U) (X : DiagramDerivedCover G H) : Prop :=
  ∀ σ : DescentStrict.Gal F, ∃ w ∈ G.pin.toSplitPinning.rootDatum.weylGroup,
    ∀ y : G.datum.Y, P.via X (w.coweightEquiv
      (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) G.pin.torus σ y)) =
        ρ σ (P.via X y)

/-- A regular height whose positive system is preserved by the given action. -/
def PreservesSigns (h : Adelic.X U →ₗ[ℤ] ℤ) : Prop :=
  ∀ p ∈ R, h p.2 ≠ 0 ∧ ∀ σ, 0 < h (ρ σ p.2) ↔ 0 < h p.2

end DescentGeometry.Fold

open DescentGeometry.Fold

/-- The quasi-split model uses a rational chamber. For a stable regular
height it can use that chamber, with no Weyl correction. -/
def DescentPinnedSystemStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (R : Pairs U) (Y : Submodule ℤ (Adelic.X U))
    (ρ : DescentStrict.Gal F →* (Adelic.X U ≃ₗ[ℤ] Adelic.X U)),
    Invariant R Y ρ → ∀ h : Adelic.X U →ₗ[ℤ] ℤ,
    ∃ (H : Pinned F) (P : Placement H U) (C : Coordinates R Y P),
      IsQuasiSplit H.group ∧ H.RationalChamber ∧
      (∀ (G : Pinned F) (X : DiagramDerivedCover G H), CoverIsogeny.Based X → WeylOnCover ρ P X) ∧
      (PreservesSigns R ρ h →
        (∀ i, H.datum.base.IsPos i ↔ 0 < h (P.pair i).2) ∧
        (∀ σ i, (P.pair ((H.pin.galoisAction σ).indexEquiv i)).2 = ρ σ (P.pair i).2) ∧
        ∀ σ y, (C.torus (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F)
          H.pin.torus σ y)).val = ρ σ (C.torus y).val)

end Langlands.Stabilization.Descent
