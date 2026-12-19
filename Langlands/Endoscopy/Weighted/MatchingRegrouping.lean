import Langlands.Endoscopy.Weighted.MatchingFibres

/-! # Regrouping the transferred regular sum over a descent family

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153,
formula (2): the sum over representatives of the matching `M(F)`-classes is
rewritten as a sum over the pairs `(y, X)` with surviving `y`, each weighted
by `c⁻¹ [Z_M(ϕ(y, X))(F) : M_{ϕ(y, X)}(F)]`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w t s

/-- W4 §5.4, p. 153, formula (2), as a finite-sum identity. `δ` is a system
of representatives of the `M`-conjugacy classes in `locus`, and `ϕ` is a
descent family whose members with a surviving component lie in `locus`.
`connectedFamily q = Z_G(ϕ q) ∩ N` and `[I : N] = c` for every surviving
component, where `c` is the number of surviving components, as in
`MatchingFibreStatement`. If the summand `Δ r * J r` vanishes when `δ r` is
conjugate to no member with a surviving component, and `T q` is the summand
`Δ r * J r / [Z_G(δ r) : connected r]` of `transferredRegularSum` at the
representative `r` of the class of `ϕ q`, then the transferred regular sum
equals the sum over the members `q` with a surviving component of
`[Z_M(ϕ q) : connectedFamily q] / c * T q`. -/
def MatchingRegroupingStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X) (M : Subgroup G)
    (locus : Set X) {R : Type s} [Fintype R] (δ : R → X) (connected : R → Subgroup G)
    (Δ J : R → ℂ)
    {Y : Type w} {Ξ : Type t} [Fintype Ξ] (index : Ξ → Y) (ϕ : Ξ → X)
    (I N : Y → Subgroup G) (connectedFamily : Ξ → Subgroup G)
    (surviving : Y → Prop) [DecidablePred surviving] (T : Ξ → ℂ),
    MatchingRepresentatives B M locus δ →
    DescentFamily B M index ϕ I N →
    (∀ q, connectedFamily q = B.centralizer (ϕ q) ⊓ N (index q)) →
    (∀ i, surviving i → (N i).relIndex (I i) = Nat.card {j // surviving j}) →
    (∀ q, surviving (index q) →
      (connectedFamily q).relIndex (B.centralizer (ϕ q) ⊓ M) ≠ 0) →
    (∀ q, surviving (index q) → ϕ q ∈ locus) →
    (∀ r, (∀ q, surviving (index q) → ¬ B.IsConjugate M (δ r) (ϕ q)) →
      Δ r * J r = 0) →
    (∀ r q, surviving (index q) → B.IsConjugate M (δ r) (ϕ q) →
      T q = Δ r * J r / ((connected r).relIndex (B.centralizer (δ r)) : ℂ)) →
    transferredRegularSum B δ connected Δ J =
      ∑ q ∈ Finset.univ.filter (fun q => surviving (index q)),
        ((connectedFamily q).relIndex (B.centralizer (ϕ q) ⊓ M) : ℂ) /
          (Nat.card {j // surviving j} : ℂ) * T q

end Langlands.Endoscopy.Weighted
