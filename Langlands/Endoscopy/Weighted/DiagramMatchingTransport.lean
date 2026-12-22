import Langlands.Endoscopy.Weighted.DiagramWeylMove

/-! # The common Galois action of the two matching transporters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- Transport to the reference tori by `g` and `h` makes the quotient
Galois equivariant. The action transported by `g` is also obtained using
the image of `c` in the neutral fixed group. -/
def DiagramReference.CompatibleTransport (D : DiagramReference F)
    (c : D.C.affinePoints 𝔸) (g : D.G.affinePoints 𝔸) (h : D.H.affinePoints 𝔸) : Prop :=
  let i := affinePointsTarget D.T.toGrp D.t 𝔸
  let j := affinePointsTarget D.U.toGrp D.u 𝔸
  let q := diagramExtensionPoints D.ξ
  let k := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 c
  ∀ σ : Γ, ∃ w : MulAut (affinePoints D.T.toGrp 𝔸),
    (∀ x, i (w x) = MulAut.conj (g * (σ • g)⁻¹) (i x)) ∧
    (∀ x, i (w x) = MulAut.conj (k * (σ • k)⁻¹) (i x)) ∧
    (∀ x, j (q (w (σ • x))) = MulAut.conj (h * (σ • h)⁻¹) (σ • j (q x)))

/-- The transporters of a regular geometric pair admit compatible
transport through the simply connected cover of the neutral fixed group. -/
def DiagramMatchingTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning → HasFixedRegularDirection D.t D.α →
    let A := CommAlgCat.of F (SeparableClosure F)
    let i := affinePointsTarget D.T.toGrp D.t A
    let j := affinePointsTarget D.U.toGrp D.u A
    let q := diagramExtensionPoints D.ξ
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B)
      (gamma : D.H.affinePoints A) (δ : X),
    Z.RationalH gamma → Z.Rational ((B.chart O.δ).symm δ) →
    IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A))) →
    IsMulCommutative (B.centralizer δ) →
    ∀ a (g : D.G.affinePoints A) (h : D.H.affinePoints A),
    δ = B.conj g (B.left (i a) O.δ) →
    gamma = MulAut.conj h⁻¹ (j (q a)) →
    ∃ c, D.CompatibleTransport c g h


end Langlands.Endoscopy.Weighted
