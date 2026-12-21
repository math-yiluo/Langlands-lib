import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.Reductive.Pinning

/-! # Fixed Weyl actions for a pinned automorphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- For a finite-order pinned automorphism, a geometric Weyl action
commutes with the twist exactly when a normalizing representative
can be taken in the neutral fixed group. -/
def DiagramPinnedNormalizerStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p) (m : ℕ), 0 < m →
    (⟨θ.groupIso⟩ : Aut G) ^ m = 1 →
    ∀ i : J ⟶ G, IsConnectedFixed ⟨θ.groupIso⟩ i →
    ∀ w : p.torus ≅ p.torus,
      ((∃ x : rationalPoints G, IsNormalizingPoint p.inclusion x w) ∧
        w.hom ≫ θ.torusIso.hom = θ.torusIso.hom ≫ w.hom) ↔
      ∃ y : rationalPoints J, IsNormalizingPoint p.inclusion (rationalPoints.map i y) w


end Langlands.Endoscopy.Weighted
