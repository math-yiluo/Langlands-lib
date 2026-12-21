import Langlands.Endoscopy.Weighted.DiagramUnramified
import Langlands.Endoscopy.Weighted.DescentStableClass

/-! # The single geometric class specified by a regular torus equation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- The geometric torus equation in the chosen reference pinning.
The two conjugating elements are geometric points. -/
def DiagramOrigin.GeometricPair (O : DiagramOrigin Z B) (gamma : D.H.affinePoints 𝔸) (δ : X) : Prop :=
  ∃ a : affinePoints D.T.toGrp 𝔸, ∃ g : D.G.affinePoints 𝔸, ∃ h : D.H.affinePoints 𝔸,
    δ = B.conj g (B.left (affinePointsTarget D.T.toGrp D.t 𝔸 a) O.δ) ∧
    gamma = MulAut.conj h (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ a))

/-- The equation cuts out one geometric orbit when the endoscopic
centralizer is commutative. An unramified diagram identifies a base point
in this orbit for any lift of the displacement from `ε` in its torus. -/
def DiagramGeometricClassStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B)
      (gamma : D.H.affinePoints A),
    IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A))) →
    (∀ δ₀, O.GeometricPair gamma δ₀ → ∀ δ, O.GeometricPair gamma δ ↔ B.IsConjugate ⊤ δ₀ δ) ∧
    ∀ [MulAction Γ X] {ε : D.H.affinePoints A} (Q : DiagramUnramified O ε)
      (c : affinePoints Q.pair.B.toGrp A) (h : D.H.affinePoints A),
    gamma = MulAut.conj h (affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k) A c) →
    let π := affinePointsTarget Q.pair.S.toGrp Q.pair.π A
    let s := affinePointsTarget Q.pair.S.toGrp Q.pair.s A
    (∃ a, π a * Q.pair.e = c) ∧
    ∀ a, π a * Q.pair.e = c →
      let δ₀ := B.left (s a) Q.point.twist.base
      O.GeometricPair gamma δ₀ ∧
      {δ | (∀ σ : Γ, σ • δ = δ) ∧ O.GeometricPair gamma δ} =
        rationalGeometricClass B Γ ⊤ δ₀


end Langlands.Endoscopy.Weighted
