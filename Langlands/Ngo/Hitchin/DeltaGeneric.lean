import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.PointedStratification
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-!
# Vanishing of `δ` on the open stratum

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemme 5.6.4 (printed p. 101), in the form
that separates the geometric input. If the cameral curve is smooth at one geometric point of the
pointed base, then `δ` vanishes on the greatest stratum of every radicial stratification of the
pointed space of simultaneous normalizations.
-/

noncomputable section

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- Ngô, 5.6.4, reduced to the existence of a smooth cameral curve, in the setting of
`DeltaAntitoneOnStrataStatement`. Suppose that at some geometric point `s` of the pointed base
the fibre of the cameral curve over the image of `s` in the generically regular open is smooth.
Then for every radicial stratification of the projection of the pointed space of simultaneous
normalizations, `δ` vanishes at every point of a greatest stratum. -/
def DeltaVanishesOnTopStratumStatement : Prop :=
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
        (∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
          (s : Spec (CommRingCat.of Ω) ⟶ (pointedBase X rs a π x).left),
          Smooth (pullback.snd
            ((cameralCover X π (regularParameter X rs a)).hom ≫ projection X U)
            (s ≫ forgetToRegular X rs a π x))) →
        ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
          (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
          ∀ (S : RadicialStratification (pointedNormalization X rs a π x p).hom)
            (i : S.strata.Index), IsTop i → ∀ y, S.strata.label y = i → δ y = 0

end Langlands.Ngo.Hitchin
