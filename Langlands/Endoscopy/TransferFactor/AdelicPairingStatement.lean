import Langlands.Endoscopy.TransferFactor.GlobalRelativeInvariant

/-! # Global torus duality and the quotient of the two pairings in LS (6.3.2) -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The functoriality part of global Tate–Nakayama duality on tori,
Kottwitz (1986) (2.1.1), Theorem 2.2 restricted to homomorphisms of tori. -/
def AdelicTorusNaturalityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U),
    IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (κ : fixedDual (geometricAction F U)) (κT : fixedDual (geometricAction F T)),
    PullsBack f κ κT → ∀ (y : TorusAdeleH1 F T) (v : ℂˣ),
      HasAdelicTorusValue F T y κT v → HasAdelicTorusValue F U (mapAdeleH1 f y) κ v

/-- LS (6.3.2), for every pair of single-torus classes and every fixed dual
point with the two specified restrictions. The second pair is the reference. -/
def AdelicPairingStatement : Prop :=
  GlobalTorusTateNakayamaStatement → AdelicTorusNaturalityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    {p : LiftedTwist F G G₀} {a b : Maximal F G₀} (r : RelativeTorus p a b)
    (κ : fixedDual (geometricAction F r.U))
    (κa : fixedDual (geometricAction F (p.choice a).scTorus))
    (κb : fixedDual (geometricAction F (p.choice b).scTorus)),
    PullsBack r.left κ κa → PullsBack r.right κ κb →
    ∀ (y : TorusAdeleH1 F (p.choice a).scTorus) (y' : TorusAdeleH1 F (p.choice b).scTorus)
      (d d' : ℂˣ), HasAdelicTorusValue F (p.choice a).scTorus y κa d →
      HasAdelicTorusValue F (p.choice b).scTorus y' κb d' →
      (∀ v, HasAdelicTorusValue F r.U (r.mu y y') κ v ↔ v = d' / d) ∧
      ∀ (γT : Lie.AffinePoints a.T.toGrp F) (δ : AdelicGroupPoints F G)
        (γT' : Lie.AffinePoints b.T.toGrp F) (δ' : AdelicGroupPoints F G),
        HasMuT p a γT δ y → HasMuT p b γT' δ' y' → r.HasValue γT δ γT' δ' κ (d' / d)

end Langlands.Endoscopy.TransferFactor.Global
