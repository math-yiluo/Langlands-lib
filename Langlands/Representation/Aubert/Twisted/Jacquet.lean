import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Jacquet.LocalizationTransition

/-! The value map on normalized Jacquet coefficients of the twisted Aubert complex. -/

noncomputable section

namespace Langlands.Aubert.Twisted

open General General.GroupTransport Jacquet.Localization

universe uG uV

/-- The action on values, from the radical `U` to its image `U'`.
On representatives the equivalence sends `[v]` to `[T v]`. -/
def jacquetMap {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    (θ : G ≃ₜ* G) (A : SmoothRep.{0, uG, uV} ℂ G) (T : A ≃ₗ[ℂ] A)
    (hT : ∀ (g : G) (v : A), T (A.representation g v) = A.representation (θ g) (T v))
    {U U' : Subgroup G} (hU : ∀ g : G, g ∈ U ↔ θ g ∈ U') :
    Coinvariants A.representation U 1 ≃ₗ[ℂ] Coinvariants A.representation U' 1 :=
  transportEquiv A.representation A.representation U U' 1 1
    (subgroupEquiv θ hU).toMulEquiv T (fun u v => hT u v) (fun _ => rfl)

/-- Under an involution the very same automorphism carries the target back. -/
theorem reverseMembership {G : Type uG} [Group G] [TopologicalSpace G]
    {θ : G ≃ₜ* G} (hθ : Function.Involutive θ) {U U' : Subgroup G}
    (hU : ∀ g : G, g ∈ U ↔ θ g ∈ U') (g : G) : g ∈ U' ↔ θ g ∈ U :=
  ((hU (θ g)).trans (by rw [hθ g])).symm

/-- Representative formula, Haar normalization and Levi equivariance, naturality
for nested radicals and the two-step action under an involution. -/
def JacquetTransportStatement : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (θ : G ≃ₜ* G) (A : SmoothRep.{0, uG, uV} ℂ G)
    (T : A ≃ₗ[ℂ] A)
    (hT : ∀ (g : G) (v : A), T (A.representation g v) = A.representation (θ g) (T v))
    (U U' : Subgroup G) (hU : ∀ g : G, g ∈ U ↔ θ g ∈ U'),
    let q := jacquetMap θ A T hT hU
    (∀ v : A, q (mk A.representation U 1 v) = mk A.representation U' 1 (T v)) ∧
    (∀ (M M' : Subgroup G) (hM : ∀ g : G, g ∈ M ↔ θ g ∈ M')
        (hc : IsClosed (U : Set G)) (hc' : IsClosed (U' : Set G))
        (hn : M ≤ Subgroup.normalizer (U : Set G))
        (hn' : M' ≤ Subgroup.normalizer (U' : Set G)) (m : M),
      let m' := subgroupEquiv θ hM m
      HaarModulus.closedRestrictCharacter U hc M hn m =
        HaarModulus.closedRestrictCharacter U' hc' M' hn' m' ∧
      HaarModulus.closedInverseHalfCharacter U hc M hn m =
        HaarModulus.closedInverseHalfCharacter U' hc' M' hn' m' ∧
      ∀ x : Coinvariants A.representation U 1,
        q (((normalizedJacquetFunctor U M hc hn).obj A).representation m x) =
          ((normalizedJacquetFunctor U' M' hc' hn').obj A).representation m' (q x)) ∧
    (∀ (N N' : Subgroup G) (hN : ∀ g : G, g ∈ N ↔ θ g ∈ N')
        (h : U ≤ N) (h' : U' ≤ N') (x : Coinvariants A.representation U 1),
      jacquetMap θ A T hT hN (transitionLinear U N h 1 1 (fun _ => rfl) A.representation x) =
        transitionLinear U' N' h' 1 1 (fun _ => rfl) A.representation (q x)) ∧
    (∀ (hθ : Function.Involutive θ), Function.Involutive T →
      ∀ x : Coinvariants A.representation U 1,
        jacquetMap θ A T hT (reverseMembership hθ hU) (q x) = x)

end Langlands.Aubert.Twisted
