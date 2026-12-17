import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.PointedStratification
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-!
# `δ` on the normalization strata when the outer group acts freely

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemme 5.6.1, 5.6.2 and 5.6.5 (printed
pp. 100–101), for the invariant `cameralDelta` of the split cameral curve when the outer group
`D` acts freely on the geometric points of the splitting cover `P`, as it does on a splitting
torsor. Only the order of `W` is assumed invertible in the ground field; the order of `D` may be
divisible by the characteristic.
-/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- Ngô, Lemme 5.6.1, for `cameralDelta` when the order of `W` is invertible in the ground field
and every nontrivial element of `D` moves every geometric point of the splitting cover `P`. The
invariant does not change under extension of algebraically closed fields, and its value at the
forgetful image of a point of the pointed base depends only on the stratum of the point, for
every radicial stratification of the projection of the pointed space of simultaneous
normalizations. -/
def DeltaConstantOnStrataFreeDeckStatement : Prop :=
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
      ((Nat.card W : ℕ) : k) ≠ 0 →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (CommRingCat.of Ω) ⟶ P.left) (d : D),
        q ≫ (F.deck d).asIso.hom.left = q → d = 1) →
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let U := regularBase X rs a
      let Δ := cameralDelta X rs a ρ π hπ P F κ
      DeltaExtensionInvariant U.left Δ ∧
      ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        ∀ (S : RadicialStratification (pointedNormalization X rs a π x p).hom)
          (i : S.strata.Index), ∃ d : ℕ, ∀ y : (pointedBase X rs a π x).left,
            S.strata.label y = i → deltaAtPoint U.left Δ (forgetToRegular X rs a π x y) = d

/-- Ngô, 5.6.2 and 5.6.5, in the setting of `DeltaConstantOnStrataFreeDeckStatement` (the order
of `W` invertible, `D` acting freely on the geometric points of `P`). Let `E` be a smooth
commutative group scheme over the pointed base such that at every geometric point the abelian
rank of the fibre of `E` plus the value of `cameralDelta` at the image point is a fixed number
`n`. Then the points of the pointed base where `δ ≥ m` form a closed set and those where
`δ = m` a locally closed set, and for every radicial stratification of the projection of the
pointed space of simultaneous normalizations, `δ` is the composite of the stratum label with an
antitone function of the strata. -/
def DeltaAntitoneOnStrataFreeDeckStatement : Prop :=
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
      ((Nat.card W : ℕ) : k) ≠ 0 →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (CommRingCat.of Ω) ⟶ P.left) (d : D),
        q ≫ (F.deck d).asIso.hom.left = q → d = 1) →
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
