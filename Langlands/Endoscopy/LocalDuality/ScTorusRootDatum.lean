import Langlands.Endoscopy.LocalDuality.EllipticTorus
import Langlands.GroupScheme.Reductive.RootDatum
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # The Galois root datum of the simply connected preimage torus -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Let `G` be connected reductive over a field `F` with separable closure `K`, and let `a` be
a choice of maximal torus `T` and simply connected cover of the derived group, with preimage
torus `U` of `T`. Then the base change to `K` of the cover is affine over `K`, and the pair
formed by it and `U_K` has a reduced root datum `P` on `(X^*(U_K), X_*(U_K))`. The roots of
`P` have no common nonzero zero on `X_*(U_K)`, and the Galois action on `X_*(U_K)` lifts to a
continuous action `ρ` by automorphisms of `P` whose coweight map at `σ` is the Galois action
of `σ⁻¹`. -/
def ScTorusRootDatumStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ a : Choice F G,
      ∃ (_ : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover).X.hom)
        (ι : Type u) (_ : Finite ι)
        (P : RootDatum ι
          (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus))
          (a.scLattice K)),
        IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) P ∧
        P.IsReduced ∧
        (∀ ν : a.scLattice K, (∀ i, P.toLinearMap (P.root i) ν = 0) → ν = 0) ∧
        ∃ ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P,
          IsOpen (ρ.ker : Set (K ≃ₐ[F] K)) ∧
          ∀ (σ : K ≃ₐ[F] K) (ν : a.scLattice K),
            (ρ σ).coweightEquiv ν = torusAction F K a.scTorus σ⁻¹ ν

end Langlands.Endoscopy.LocalDuality
