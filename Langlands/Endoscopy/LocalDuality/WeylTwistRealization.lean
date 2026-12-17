import Langlands.Endoscopy.LocalDuality.EllipticTorus
import Langlands.GroupScheme.Reductive.RootDatum
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Realizing elliptic Weyl twists of a maximal torus in a quasi-split local group -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Let `G` be quasi-split over a nonarchimedean local field `F` with separable closure `K`.
There is a choice `a` of maximal torus and simply connected derived cover, with preimage torus
`U`, such that every elliptic Weyl twist of the Galois action on `X_*(U_K)` is realized by
another choice. Precisely, let `P` be a root datum of the base change to `K` of the cover and
`U_K`, let `ρ` be an action of `Gal(K/F)` by automorphisms of `P` whose coweight map at `σ` is
the Galois action of `σ⁻¹`, and let `w` be a locally constant function to the Weyl group of `P`
with `σ ↦ w σ * ρ σ` multiplicative, such that no nonzero coweight is fixed by the coweight
maps of all `w σ * ρ σ`. Then there are a choice `b`, with preimage torus `U'`,
and an isomorphism `X_*(U_K) ≃ X_*(U'_K)` carrying the coweight map of `w σ * ρ σ` to the
Galois action of `σ⁻¹` on `X_*(U'_K)`. -/
def WeylTwistRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsQuasiSplit G →
    ∃ a : Choice F G,
      ∀ [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover).X.hom]
        (ι : Type u)
        (P : RootDatum ι
          (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus))
          (a.scLattice K)),
        IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) P →
        ∀ ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P,
          (∀ (σ : K ≃ₐ[F] K) (ν : a.scLattice K),
            (ρ σ).coweightEquiv ν = torusAction F K a.scTorus σ⁻¹ ν) →
        ∀ w : (K ≃ₐ[F] K) → P.weylGroup, IsLocallyConstant w →
          (∀ σ τ : K ≃ₐ[F] K, (w (σ * τ) : RootPairing.Aut P) * ρ (σ * τ) =
            ((w σ : RootPairing.Aut P) * ρ σ) * ((w τ : RootPairing.Aut P) * ρ τ)) →
          (∀ ν : a.scLattice K, (∀ σ : K ≃ₐ[F] K,
            ((w σ : RootPairing.Aut P) * ρ σ).coweightEquiv ν = ν) → ν = 0) →
          ∃ (b : Choice F G) (e : a.scLattice K ≃ₗ[ℤ] b.scLattice K),
            ∀ (σ : K ≃ₐ[F] K) (ν : a.scLattice K),
              e (((w σ : RootPairing.Aut P) * ρ σ).coweightEquiv ν) =
                torusAction F K b.scTorus σ⁻¹ (e ν)

end Langlands.Endoscopy.LocalDuality
