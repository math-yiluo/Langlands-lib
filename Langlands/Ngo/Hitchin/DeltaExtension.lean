import Langlands.Ngo.Hitchin.Delta

/-!
# Field extension invariance of `δ`

The invariant `cameralDelta` of Ngô's Corollaire 4.9.4 does not change under an extension of
algebraically closed fields, without a mark on the curve and without a projectivity hypothesis.
-/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Over an arbitrary base scheme `B`, let `X` be smooth and quasi-compact over `B`, let
`π : T ⟶ C` be finite over `X` and `P` finite over `X` with deck sections `F`, with finite groups
`W` and `D`. Then `cameralDelta` on the generically regular open is invariant under extensions of
algebraically closed fields. -/
def CameralDeltaExtensionInvariantStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) [Smooth X.hom] [QuasiCompact X.hom]
    (A : Over B) (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left]
    (rs : C.left.Opens) (Wₛ : GroupScheme X.left) (ρ : SchemeAction Wₛ T)
    (hπ : ρ.IsInvariant π) (a : Parameter X C A)
    (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
    (P : Over X.left) [IsFinite P.hom] (F : DeckSections P Wₛ φ)
    (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)),
    DeltaExtensionInvariant (regularBase X rs a).left (cameralDelta X rs a ρ π hπ P F κ)

end Langlands.Ngo.Hitchin
