import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistence

/-! # A Galois section obstruction to realizing a regular elliptic pair -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Matrix.GeneralLinearGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- For the pinned action of the quasi-split unitary group of degree two, an
involution acting by inversion on the torus forces triviality of `κ` in the
presence of a realizing triple with a section over the Galois group. -/
def PairSectionObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsConnectedReductive G → ∀ (p : RegularPair F G) (σ : Gal(AlgebraicClosure F/F)),
    σ * σ = 1 → (∀ v, torusAction p.1.rep.a σ v = -v) →
    ∀ (ρ : ComplexGL 2 →* ComplexGL L.n), Function.Injective ρ → ρ.range = L.dual →
    ∀ (r : ComplexGL L.n), (r, σ) ∈ L.group → r * r = 1 →
    (∀ g, r * ρ g * r⁻¹ = ρ (scalar (Fin 2) (det g)⁻¹ * g)) →
    ∀ (A : GaloisEllipticTriple F L) (z : EndoscopicClasses M A), ComesFrom M A z p →
    ∀ (s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n), (∀ τ, (s τ, τ) ∈ A.D.group) →
    p.2.val.val = 1

end Langlands.Stabilization.Elliptic.GaloisTransfer
