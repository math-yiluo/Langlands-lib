import Langlands.GroupScheme.FixedWeil.BaseChange

/-! # Connectedness over a free orbit -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A smooth affine group represented as fixed Weil restriction of a split
 torus is connected when the geometric cover is a single free orbit. -/
def FreeWeilConnectedStatement : Prop :=
  ∀ {F C X : Type u} [Field F] [CommRing C] [Algebra F C] [Module.Finite F C]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (C →ₐ[F] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L] (p : C →ₐ[F] L),
    (Nat.card W : F) ≠ 0 → Module.finrank F C = Nat.card W →
    Function.Injective (fun w => p.comp (ρ w)) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [Smooth G.X.hom] [IsAffineHom G.X.hom],
    (G.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ) → ConnectedSpace G.X.left

end Langlands.Ngo.Local
