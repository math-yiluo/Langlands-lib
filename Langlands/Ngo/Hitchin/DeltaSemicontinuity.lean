import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.PointedStratification
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-!
# Semicontinuity of `δ` and the strata of constant `δ`

Ngô, *Le lemme fondamental pour les algèbres de Lie*, 5.6.2 and 5.6.5 (printed pp. 100–101).
Given a smooth commutative group scheme over the pointed base whose abelian rank is
complementary to `δ`, the invariant `δ` is upper semicontinuous, its level sets are locally
closed, and on the normalization strata it is a decreasing function of the stratum.
-/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- Ngô, 5.6.2 and 5.6.5, in the setting of `DeltaConstantOnStrataStatement`. Let `E` be a smooth
commutative group scheme over the pointed base such that at every geometric point the abelian
rank of the fibre of `E` plus the value of `cameralDelta` at the image point is a fixed number
`n`. Then the points of the pointed base where `δ ≥ m` form a closed set and those where
`δ = m` a locally closed set, and for every radicial stratification of the projection of the
pointed space of simultaneous normalizations, `δ` is the composite of the stratum label with an
antitone function of the strata. -/
def DeltaAntitoneOnStrataStatement : Prop :=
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
      let δ : (pointedBase X rs a π x).left → ℕ :=
        fun y => deltaAtPoint U.left Δ (forgetToRegular X rs a π x y)
      ∀ (E : CommGroupScheme (pointedBase X rs a π x).left) (n : ℕ), Smooth E.X.hom →
        (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
          (s : Spec (CommRingCat.of Ω) ⟶ (pointedBase X rs a π x).left) (r t : ℕ),
          HasChevalleyRanks ((CommGroupScheme.baseChange s).obj E) r t →
            r + Δ Ω (s ≫ forgetToRegular X rs a π x) = n) →
        (∀ m : ℕ, IsClosed {y | m ≤ δ y} ∧ IsLocallyClosed {y | δ y = m}) ∧
        ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
          (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
          ∀ S : RadicialStratification (pointedNormalization X rs a π x p).hom,
            ∃ δS : S.strata.Index → ℕ, Antitone δS ∧ ∀ y, δ y = δS (S.strata.label y)

end Langlands.Ngo.Hitchin
