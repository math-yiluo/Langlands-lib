import Langlands.Endoscopy.LocalDuality.WeylTwistRealization
import Langlands.GroupScheme.GaloisPointRational

/-! # Lifting elliptic Weyl cocycles to normalizer cocycles over a nonarchimedean local field -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Let `H` be connected reductive over a nonarchimedean local field `F` with separable closure
`K`, and `i : U ⟶ H` a maximal torus. Let `P` be a root datum of `i_K`, let `ρ` be an action of
`Gal(K/F)` by automorphisms of `P` whose coweight map at `σ` is the Galois action of `σ⁻¹` on
`X_*(U_K)`, and let `w` be a locally constant function to the Weyl group of `P` with
`σ ↦ w σ * ρ σ` multiplicative and with no nonzero coweight fixed by all coweight maps of
`w σ * ρ σ`. Then there is a locally constant family `n` of `K`-points of `H` satisfying the
cocycle identity `n (σ τ) = n σ · σ(n τ)`, such that each `n σ` normalizes `U_K` through an
automorphism `θ` whose action `ν ↦ ν ≫ θ` on cocharacters, composed after the Galois action of
`σ`, is the coweight map of `w σ⁻¹ * ρ σ⁻¹`. -/
def NormalizerCocycleLiftStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive H →
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ H), IsMaximalTorus i →
    ∀ [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom]
      (I : Type u)
      (P : RootDatum I
        (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))),
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P →
      ∀ ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P,
        (∀ (σ : K ≃ₐ[F] K)
            (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)),
          (ρ σ).coweightEquiv ν = torusAction F K U σ⁻¹ ν) →
      ∀ w : (K ≃ₐ[F] K) → P.weylGroup, IsLocallyConstant w →
        (∀ σ τ : K ≃ₐ[F] K, (w (σ * τ) : RootPairing.Aut P) * ρ (σ * τ) =
          ((w σ : RootPairing.Aut P) * ρ σ) * ((w τ : RootPairing.Aut P) * ρ τ)) →
        (∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
          (∀ σ : K ≃ₐ[F] K, ((w σ : RootPairing.Aut P) * ρ σ).coweightEquiv ν = ν) → ν = 0) →
        ∃ n : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H),
          IsLocallyConstant n ∧
          (∀ σ τ : K ≃ₐ[F] K, n (σ * τ) = n σ * rationalConjugate F K H σ (n τ)) ∧
          ∀ σ : K ≃ₐ[F] K,
            ∃ θ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U ≅
                (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U,
              IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
                ((GroupScheme.baseChange (algebraBaseMap F K)).map i) (n σ) θ ∧
              ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
                torusAction F K U σ ν ≫ θ.hom =
                  ((w σ⁻¹ : RootPairing.Aut P) * ρ σ⁻¹).coweightEquiv ν

end Langlands.Endoscopy.LocalDuality
