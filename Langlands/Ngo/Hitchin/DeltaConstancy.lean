import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.PointedStratification

/-!
# Constancy of `δ` on the normalization strata of the pointed base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemme 5.6.1 (printed p. 100). The function
`ã ↦ δ_a` on the pointed base is constant on each stratum of a radicial stratification of the
space of simultaneous normalizations over the pointed base.
-/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Ngô, Lemme 5.6.1, for the invariant `cameralDelta` of the split cameral curve with
coefficients in the toral Lie algebra of a lattice `L`, when the orders of `W` and of the outer
group `D` are invertible in the ground field. The invariant does not change under extension of
algebraically closed fields, and its value at the forgetful image of a point of the pointed base
depends only on the stratum of the point, for every radicial stratification of the projection
of the pointed space of simultaneous normalizations. -/
def DeltaConstantOnStrataStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (Wₛ : GroupScheme X.left) [IsFinite Wₛ.X.hom] [Etale Wₛ.X.hom]
      (ρ : SchemeAction Wₛ T) (hπ : ρ.IsInvariant π) (a : Parameter X C A) (x : A ⟶ X)
      (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
      (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (F : DeckSections P Wₛ φ)
      (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)),
      ((Nat.card W * Nat.card D : ℕ) : k) ≠ 0 →
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let U := regularBase X rs a
      let Δ := cameralDelta X rs a ρ π hπ P F κ
      DeltaExtensionInvariant U.left Δ ∧
      ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        ∀ (S : RadicialStratification (pointedNormalization X rs a π x p).hom)
          (i : S.strata.Index), ∃ d : ℕ, ∀ y : (pointedBase X rs a π x).left,
            S.strata.label y = i → deltaAtPoint U.left Δ (forgetToRegular X rs a π x y) = d

end Langlands.Ngo.Hitchin
