import Langlands.AlgebraicGeometry.LocallyFreeRank
import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Lifting truncated sections at finitely many discs of a curve

On a smooth proper curve over a field `K`, a family of truncated formal discs
`Spec K⟦t⟧/(tᴺ) ⟶ Y` with pairwise disjoint images cuts out an effective divisor `E` of
degree `n N`, and every family of sections of a quasi-coherent module `M` over the truncated
discs is the restriction of a global section of `M` as soon as `H¹(Y, 𝒪_Y(-E) ⊗ M) = 0`.
Combined with a vanishing theorem that is uniform in the base field, this gives the
large-degree interpolation of jets used in the proof of Proposition 5.7.2 of Ngô,
*Le lemme fondamental pour les algèbres de Lie* (printed p. 103).
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.CurveTruncatedDisc

/-- The truncated formal disc `Spec K⟦t⟧/(tᴺ)` over a field `K`. -/
noncomputable abbrev truncatedDisc (K : Type u) [Field K] (N : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}))

/-- The structure morphism `Spec K⟦t⟧/(tᴺ) ⟶ Spec K`, given by the constant power series. -/
noncomputable abbrev truncatedDiscHom (K : Type u) [Field K] (N : ℕ) : truncatedDisc K N ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})).comp
      (PowerSeries.C (R := K))))

/-- Let `Y` be a smooth proper curve over a field `K` and `δ i : Spec K⟦t⟧/(tᴺ) ⟶ Y`,
`i < n`, closed immersions over `K` with pairwise disjoint images. There is an invertible
ideal sheaf `J` of degree `-n N` (the ideal sheaf `𝒪_Y(-E)` of the union of the images) such
that for every quasi-coherent module `M` with `H¹(Y, J ⊗ M) = 0`, every family of global
sections of the pullbacks `δ i^* M` is the family of pullbacks of one global section of
`M`. -/
def RestrictionStatement : Prop :=
  ∀ (K : Type u) [Field K] (Y : Scheme.{u}) [Y.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    (n N : ℕ) (δ : Fin n → (truncatedDisc K N ⟶ Y)),
    (∀ i, IsClosedImmersion (δ i)) → (∀ i, δ i ≫ Y ↘ Spec (.of K) = truncatedDiscHom K N) →
    Pairwise (fun i j => Disjoint (Set.range (δ i).base) (Set.range (δ j).base)) →
    ∃ J : Y.IdealSheafData, J.IsInvertible ∧ J.toModules.degree K = -((n * N : ℕ) : ℤ) ∧
      ∀ (M : Y.Modules) [SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) M],
        Subsingleton ((J.toModules ⊗ M).H 1) →
        ∀ m : ∀ i, Γ((Scheme.Modules.pullback (δ i)).obj M, ⊤),
          ∃ s : Γ(M, ⊤), ∀ i,
            Langlands.Scheme.Modules.sectionPullbackLE (δ i) M (U := ⊤) (V := ⊤)
              (fun _ _ => by simp) s = m i

/-- Let `X` be a smooth proper geometrically connected curve over a field `k` and `F` a
locally free module of rank `r` on `X`. There is `d₀ : ℤ` such that for every field
extension `K/k`, every invertible module `L` on `X_K = X ×_k K`, all `n N : ℕ` with
`deg L ≥ d₀ + n N`, and all closed immersions `δ i : Spec K⟦t⟧/(tᴺ) ⟶ X_K` over `K`, `i < n`,
with pairwise disjoint images, every family of global sections of the pullbacks
`δ i^* (F_K ⊗ L)` is the family of pullbacks of one global section of `F_K ⊗ L`. Here `F_K`
is the pullback of `F` along the projection `X_K ⟶ X` and `deg L` is computed over `K`. -/
def UniformRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] (F : X.Modules) (r : ℕ),
    Langlands.Scheme.Modules.IsLocallyFreeOfRank F r →
    ∃ d₀ : ℤ, ∀ (K : Type u) [Field K] [Algebra k K]
      (L : (pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Modules),
      L.IsInvertible → ∀ n N : ℕ, d₀ + ((n * N : ℕ) : ℤ) ≤ L.degree K →
      ∀ δ : Fin n → (truncatedDisc K N ⟶
          pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
        (∀ i, IsClosedImmersion (δ i)) →
        (∀ i, δ i ≫ pullback.snd (X ↘ Spec (.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) = truncatedDiscHom K N) →
        Pairwise (fun i j => Disjoint (Set.range (δ i).base) (Set.range (δ j).base)) →
        ∀ m : ∀ i, Γ((Scheme.Modules.pullback (δ i)).obj
            ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of k))
              (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F ⊗ L), ⊤),
          ∃ s : Γ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of k))
              (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F ⊗ L, ⊤), ∀ i,
            Langlands.Scheme.Modules.sectionPullbackLE (δ i) _ (U := ⊤) (V := ⊤)
              (fun _ _ => by simp) s = m i

end Langlands.AlgebraicGeometry.CurveTruncatedDisc
