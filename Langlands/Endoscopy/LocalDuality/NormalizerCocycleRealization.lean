import Langlands.Endoscopy.LocalDuality.EllipticTorus
import Langlands.GroupScheme.GaloisPointRational

/-! # Realizing normalizer cocycles of the simply connected preimage torus by maximal tori -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
  GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Let `G` be connected reductive over a nonarchimedean local field `F` with separable closure
`K`, and let `a` be a choice of maximal torus and simply connected derived cover, with preimage
torus `U` in the cover. Let `n` be a locally constant family of `K`-points of the cover with
`n (σ τ) = n σ · σ(n τ)`, each `n σ` normalizing `U_K` through an automorphism `θ σ`. Then
there are a choice `b`, with preimage torus `U'`, and an isomorphism `e : X_*(U_K) ≃ X_*(U'_K)`
carrying `ν ↦ σ(ν) ≫ θ σ` to the Galois action of `σ` on `X_*(U'_K)`. -/
def NormalizerCocycleRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (a : Choice F G)
      (n : (K ≃ₐ[F] K) →
        rationalPoints (baseChanged F K a.cover))
      (θ : (K ≃ₐ[F] K) →
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ≅
          (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)),
      IsLocallyConstant n →
      (∀ σ τ : K ≃ₐ[F] K, n (σ * τ) = n σ * rationalConjugate F K a.cover σ (n τ)) →
      (∀ σ : K ≃ₐ[F] K,
        IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) (n σ) (θ σ)) →
      ∃ (b : Choice F G) (e : a.scLattice K ≃ₗ[ℤ] b.scLattice K),
        ∀ (σ : K ≃ₐ[F] K) (ν : a.scLattice K),
          e (torusAction F K a.scTorus σ ν ≫ (θ σ).hom) = torusAction F K b.scTorus σ (e ν)

end Langlands.Endoscopy.LocalDuality
