import Langlands.Stabilization.Geometric.Descent.ParameterRepresentative
import Langlands.Stabilization.Geometric.Descent.ParameterComponentFixed
import Langlands.Stabilization.Geometric.Descent.ComponentDescent

/-! # Stable component factors for matched pairs -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup
open Singular Coefficient Elliptic Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
  {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (c : MatchedPair M h)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI
open GroupScheme.GaloisPointComparison

variable {Q : GroupScheme (Spec (CommRingCat.of F))} {hQ : IsConnectedReductive Q}
  {y : rationalPoints Q}

/-- A rational model of the upper endoscopic point with compatible torus descent. -/
abbrev PointModel (c : MatchedPair M h) (hQ : IsConnectedReductive Q) (y : rationalPoints Q) :=
  RationalRepresentative (T := E.choice.torus) (Ω := AlgebraicClosure F) c.above.inclusion
    (rationalPoints.map c.above.inclusion E.geometricSection) hQ y

variable (hG : IsConnectedReductive G) (r : c.PointModel hQ y)
local notation "Ω" => AlgebraicClosure F
local notation "Z" => fullCentralizer hQ y

/-- The two actions agree on components. The proof uses a normalizing point
 over the algebraic closure for the given component. -/
theorem components_conjugate (σ : Γ)
    (q : RationalComponentQuotient (baseChanged F Ω (Z).group)) :
    c.componentAction hG σ (r.components c.above_reductive q) =
      r.components c.above_reductive (rationalComponentConjugate F Ω (Z).group σ q) := by
  obtain ⟨w, hw⟩ := c.componentMap_surjective hG (r.components c.above_reductive q)
  have hm := c.componentMap_spec hG w
  rw [hw] at hm
  obtain ⟨d, hd, hp⟩ := hm
  change c.conjugateComponent hG σ _ = _
  rw [← hw, c.conjugateComponent_map]
  apply c.matches_unique (c.componentMap_spec hG (c.conjugateWeyl σ w))
  exact ⟨_, hd.conjugate σ, r.conjugate c.above_reductive σ hp⟩

/-- The stable denominator is the group of fixed geometric components. -/
def stableEquiv (r : c.PointModel hQ y) : StableComponents hQ y ≃ c.fixedComponents hG :=
  (stableComponentFixedEquiv hQ y).toEquiv.trans
    (Equiv.subtypeEquiv (r.components c.above_reductive).toEquiv (fun q => by
      change (∀ σ : Γ, rationalComponentConjugate F Ω (Z).group σ q = q) ↔
        ∀ σ : Γ, c.componentAction hG σ (r.components c.above_reductive q) =
          r.components c.above_reductive q
      exact forall_congr' fun σ => by rw [c.components_conjugate hG r,
        (r.components c.above_reductive).injective.eq_iff]))

/-- Weyl quotient description with fixed cosets taken after the geometric quotient. -/
def stableWeylEquiv (r : c.PointModel hQ y) : StableComponents hQ y ≃ c.weyl.components :=
  (c.stableEquiv hG r).trans (c.fixedEquiv hG).symm

include r in
theorem order_stable : Nat.card B.D.Out =
    Nat.card ((base h).shifts (dualCentreMap hI hG i)) * Nat.card c.pairClasses *
      Nat.card (StableComponents hQ y) := by
  rw [Nat.card_congr (c.stableEquiv hG r)]
  exact c.order_fixed hG

include r in
theorem weight_stable : (Nat.card c.pairClasses : ℂ)⁻¹ * (Nat.card (StableComponents hQ y) : ℂ)⁻¹ =
    Nat.card ((base h).shifts (dualCentreMap hI hG i)) * (Nat.card B.D.Out : ℂ)⁻¹ := by
  rw [Nat.card_congr (c.stableWeylEquiv hG r)]
  exact c.weight hG

end Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair
