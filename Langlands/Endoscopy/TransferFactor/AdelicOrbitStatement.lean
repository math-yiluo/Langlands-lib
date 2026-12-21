import Langlands.Endoscopy.TransferFactor.OrbitGeometry

/-! # The single-torus class under conjugacy and transport -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The cohomological comparison behind LS Lemma 6.3.B. The quotient of the
classes at conjugate points comes from the kernel of the map to the full torus. -/
def AdelicOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    (p : LiftedTwist F G G₀), IsAdelicTwist p →
  ∀ (a : Maximal F G₀) (t : Lie.AffinePoints a.T.toGrp F), OrbitGeometry p a t →
    (∀ δ, IsAdelicImageAt p a t δ → ∃ y, HasMuT p a t δ y) ∧
    (∀ δ₀, IsAdelicImageAt p a t (diagonal F G δ₀) → HasMuT p a t (diagonal F G δ₀) 1) ∧
    (∀ δ x : AdelicGroupPoints F G, IsAdelicImageAt p a t δ →
      IsAdelicImageAt p a t (x * δ * x⁻¹)) ∧
    (∀ (δ x : AdelicGroupPoints F G) (y y' : TorusAdeleH1 F (p.choice a).scTorus),
      HasMuT p a t δ y → HasMuT p a t (x * δ * x⁻¹) y' →
      IsTorusVariation (p.choice a) (y' * y⁻¹)) ∧
    ∀ (b : Maximal F G₀) (t' : Lie.AffinePoints b.T.toGrp F), OrbitGeometry p b t' →
    ∀ (r : OrbitTransport p a t b t') (δ : AdelicGroupPoints F G)
      (y : TorusAdeleH1 F (p.choice a).scTorus),
      HasMuT p a t δ y → HasMuT p b t' δ (mapAdeleH1 r.e.hom y)

end Langlands.Endoscopy.TransferFactor.Global
