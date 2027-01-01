import Langlands.Stabilization.Descent.ParameterPairs

/-! # Localization and endoscopic change in the coordinates of a frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

/-- The Weyl element before any change of coordinates. -/
def value (p : MW.Raw A D) (σ : Gal F) : A.T.weyl := ⟨p.ω σ, p.weyl σ⟩

/-- The positive endoscopic image, specified in the target frame by its
point and by left correction in the connected Weyl group at every lift. -/
def EndoscopicImage {L' : QuasiSplitChart F}
    {G' : GroupScheme (Spec (CommRingCat.of F))} {θ' : G' ≅ G'}
    {A' : MW.Frame L'} {D' : TwistedInnerForm θ' L'} {M' : Model A' D'}
    (f : Change M.coords M'.coords) (p : MW.Raw A D) (q : MW.Parameter A' D') : Prop :=
  q.val.mu = f.torus p.mu ∧ ∀ y, A'.T.Represents y q.val.mu → ∀ σ,
    q.val.ω σ * ((show A'.T.weyl from f.weyl (value p σ) * f.shift σ).val)⁻¹ ∈ A'.localWeyl y

/-- The unshifted formula over a completion and the positively corrected
formula over the original field. In the square the vertical maps use the
same decomposition group and the bottom shift is the restricted top shift. -/
structure Changes (C : Comparison M) : Prop where
  restrict : ∀ (v : Place F) {B : Coordinates (Geometric.AtPlace F v)}
    (r : Change M.coords B), r.IsRestriction → ∀ p : MW.Parameter A D,
    (r.onPair (C.pair p.val)).mu = r.torus p.val.mu ∧
    (∀ σ, (r.onPair (C.pair p.val)).omega σ = r.weyl (value p.val (r.restrict σ))) ∧
    ∀ (H : Chambers B), ∃! q : Pair B, H.Normalized q ∧ q.mu = r.torus p.val.mu ∧
      (∀ σ, q.omega σ * (r.weyl (value p.val (r.restrict σ)))⁻¹ ∈ B.central q.mu) ∧
      q.classOf = r.onStab (C.phi (Quotient.mk (MW.conjugacy A D) p))
  endoscopic : ∀ {L' : QuasiSplitChart F}
    {G' : GroupScheme (Spec (CommRingCat.of F))} {θ' : G' ≅ G'}
    {A' : MW.Frame L'} {D' : TwistedInnerForm θ' L'} {M' : Model A' D'}
    (C' : Comparison M') (f : Change M.coords M'.coords), f.IsEndoscopic →
    ∀ p : MW.Parameter A D, (∃! q : MW.Parameter A' D', EndoscopicImage f p.val q) ∧
    ∀ q : MW.Parameter A' D', EndoscopicImage f p.val q →
      C'.phi (Quotient.mk (MW.conjugacy A' D') q) =
        f.onStab (C.phi (Quotient.mk (MW.conjugacy A D) p))
  square : ∀ (v : Place F) {B : Coordinates F} {U V : Coordinates (Geometric.AtPlace F v)}
    (f : Change M.coords B) (g : Change U V) (r : Change M.coords U) (s : Change B V),
    f.IsEndoscopic → g.IsEndoscopic → r.IsRestriction → s.IsRestriction →
    r.restrict = s.restrict → (∀ m, s.torus (f.torus m) = g.torus (r.torus m)) →
    (∀ w, s.weyl (f.weyl w) = g.weyl (r.weyl w)) →
    (∀ σ, s.weyl (f.shift (s.restrict σ)) = g.shift σ) →
    ∀ z : MW.Stab A D, s.onStab (f.onStab (C.phi z)) = g.onStab (r.onStab (C.phi z))

/-- Compatibility on the common parameter data of VII.1.4 and VII.1.7. -/
def ParameterChangesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D} (C : Comparison M),
    Changes C

end Langlands.Stabilization.Descent.PrenormParameters
