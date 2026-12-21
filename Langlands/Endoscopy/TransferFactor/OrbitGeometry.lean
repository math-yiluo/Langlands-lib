import Langlands.Endoscopy.TransferFactor.GlobalRelativeInvariant
import Langlands.Endoscopy.TransferFactor.AdelicFactor
import Langlands.Stabilization.Elliptic.TorusVariation

/-! # Geometric data for comparing adelic conjugators -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
    {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    (p : LiftedTwist F G G₀) (a : Maximal F G₀)

local notation "K" => AlgebraicClosure F
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "σact" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)

/-- The inclusion of the preimage torus on geometric adelic points. -/
abbrev scOver : OverAdeles F (p.choice a).scTorus.toGrp →* OverAdeles F p.cover :=
  GroupScheme.affinePointsTarget (p.choice a).scTorus.toGrp (p.choice a).scInclusion (CommAlgCat.of F B)

/-- The inclusion of the maximal torus on geometric adelic points. -/
abbrev Maximal.over : OverAdeles F a.T.toGrp →* OverAdeles F G₀ :=
  GroupScheme.affinePointsTarget a.T.toGrp a.i (CommAlgCat.of F B)

/-- Diagonal extension of a rational torus point into the ambient group. -/
abbrev Maximal.target (t : Lie.AffinePoints a.T.toGrp F) : OverAdeles F G₀ :=
  geometricDiagonal F G₀ (GaloisPoint.extend F K G₀ (a.point t))

/-- The factor set of the chosen lifts, viewed on geometric adeles. -/
def LiftedTwist.defect (σ τ : Γ) : OverAdeles F p.cover :=
  let u := geometricDiagonal F p.cover ∘ p.u
  u σ * σact p.cover σ (u τ) * (u (σ * τ))⁻¹

/-- Compatibility of the inner twist with Galois action after passage to
geometric adeles and centrality of the factor set. -/
structure IsAdelicTwist : Prop where
  realizes : ∀ (x : AdelicGroupPoints F G) (σ : Γ),
    let u := p.coverMap (geometricDiagonal F p.cover (p.u σ))
    p.twistedPoint x = u * σact G₀ σ (p.twistedPoint x) * u⁻¹
  central : ∀ σ τ, p.defect σ τ ∈ Subgroup.center (OverAdeles F p.cover)
  continuous : ∀ h : OverAdeles F p.cover, IsLocallyConstant (p.cochain h)

variable (t : Lie.AffinePoints a.T.toGrp F)

/-- Pointwise geometry of the strongly regular orbit. The final two conditions
specify lifting of geometric conjugators, including specialization on rational
points. -/
structure OrbitGeometry : Prop where
  mono : Function.Injective a.over
  scMono : Function.Injective (scOver p a)
  reflectsDiagonal : ∀ z, scOver p a z ∈ (geometricDiagonal F p.cover).range →
    z ∈ (geometricDiagonal F (p.choice a).scTorus.toGrp).range
  centralizer : ∀ g, g * a.target t = a.target t * g → g ∈ a.over.range
  preimage : ∀ h, p.coverMap h * a.target t = a.target t * p.coverMap h →
    h ∈ (scOver p a).range
  lift : ∀ (δ : AdelicGroupPoints F G) (g : OverAdeles F G₀),
    g * p.twistedPoint δ * g⁻¹ = a.target t → ∃ h, ConjugatesTo p a t δ h
  specialize : ∀ (δ₀ : Lie.AffinePoints G F) (h : OverAdeles F p.cover),
    ConjugatesTo p a t (diagonal F G δ₀) h → ∃ k : Lie.AffinePoints p.cover K,
      ConjugatesTo p a t (diagonal F G δ₀) (geometricDiagonal F p.cover k)

/-- Two admissible torus images compared by a geometric element of the cover.
The isomorphism it induces on the preimage tori is defined over the ground field. -/
structure OrbitTransport (b : Maximal F G₀) (t' : Lie.AffinePoints b.T.toGrp F) where
  k : Lie.AffinePoints p.cover K
  e : (p.choice a).scTorus ≅ (p.choice b).scTorus
  conjugate : let g := p.coverMap (geometricDiagonal F p.cover k)
              g * a.target t * g⁻¹ = b.target t'
  transport : ∀ z : OverAdeles F (p.choice a).scTorus.toGrp, let g := geometricDiagonal F p.cover k
              scOver p b (torusMap e.hom B z) = g * scOver p a z * g⁻¹

end Langlands.Endoscopy.TransferFactor.Global
