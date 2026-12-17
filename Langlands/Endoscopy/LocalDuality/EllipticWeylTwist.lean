import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! # Elliptic Weyl twists of Galois actions on root data over local fields -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- Let `F` be a nonarchimedean local field with separable closure `K`, and let `P` be a
reduced root datum on `(M, N)` whose roots have no common nonzero zero on the coweights `N`.
Every continuous action `ρ` of `Gal(K/F)` by automorphisms of `P` can be twisted by a locally
constant Weyl cocycle `w`, meaning that `σ ↦ w σ * ρ σ` is again multiplicative, so that the
twisted action has no nonzero fixed coweight. -/
def EllipticWeylTwistStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (ι M N : Type u) [Finite ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum ι M N), P.IsReduced →
    (∀ ν : N, (∀ i, P.toLinearMap (P.root i) ν = 0) → ν = 0) →
    ∀ ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P, IsOpen (ρ.ker : Set (K ≃ₐ[F] K)) →
      ∃ w : (K ≃ₐ[F] K) → P.weylGroup, IsLocallyConstant w ∧
        (∀ σ τ : K ≃ₐ[F] K, (w (σ * τ) : RootPairing.Aut P) * ρ (σ * τ) =
          ((w σ : RootPairing.Aut P) * ρ σ) * ((w τ : RootPairing.Aut P) * ρ τ)) ∧
        ∀ ν : N, (∀ σ : K ≃ₐ[F] K,
          ((w σ : RootPairing.Aut P) * ρ σ).coweightEquiv ν = ν) → ν = 0

end Langlands.Endoscopy.LocalDuality
