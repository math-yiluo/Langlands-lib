import Langlands.Endoscopy.Weighted.RegularSupport

/-! # Fibres of the descent parametrization of matching Levi classes

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153: the
number of pairs `(y', X')` whose element `ϕ(y', X')` is `M(F)`-conjugate to a
given `ϕ(y, X)`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w t

/-- The properties of a descent family `ϕ` indexed by pairs `q = (y, X)` that
the fibre count uses. `index q` is the component `y` of `q`. For a component
`i`, `I i` and `N i` are the groups of rational points of `I_{yηy⁻¹}` and of
the connected centralizer `M_{yηy⁻¹}`.

`conj` is the conjugacy criterion: `M`-conjugate members of the family have the
same component and are conjugate under `I` of that component. `separates` and
`covers` say that the members with a fixed component represent the
`N`-conjugacy classes in the `I`-conjugacy classes they meet. -/
structure DescentFamily {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)
    (M : Subgroup G) {Y : Type w} {Ξ : Type t} (index : Ξ → Y) (ϕ : Ξ → X)
    (I N : Y → Subgroup G) : Prop where
  le : ∀ i, N i ≤ I i
  le_levi : ∀ i, I i ≤ M
  normal : ∀ i, ((N i).subgroupOf (I i)).Normal
  conj : ∀ p q, B.IsConjugate M (ϕ p) (ϕ q) →
    index q = index p ∧ B.IsConjugate (I (index p)) (ϕ p) (ϕ q)
  separates : ∀ p q, index q = index p → B.IsConjugate (N (index p)) (ϕ p) (ϕ q) → p = q
  covers : ∀ p, ∀ g ∈ I (index p),
    ∃ q, index q = index p ∧ B.IsConjugate (N (index p)) (B.conj g (ϕ p)) (ϕ q)
  centralizer_le : ∀ p, B.centralizer (ϕ p) ⊓ M ≤ I (index p)

/-- The fibre count of W4 §5.4, p. 153. For a descent family and its
connected centralizers `connected q = Z_M(ϕ q)(F) ∩ N`, the number of members
`M`-conjugate to `ϕ p`, times `[Z_M(ϕ p)(F) : M_{ϕ p}(F)]`, is
`[I(F) : N(F)]` for the component of `p`. If this index equals the number `c`
of surviving components for every surviving component, the same holds for the
members with a surviving component, with `c` on the right. -/
def MatchingFibreStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X) (M : Subgroup G)
    {Y : Type w} {Ξ : Type t} (index : Ξ → Y) (ϕ : Ξ → X) (I N : Y → Subgroup G)
    (connected : Ξ → Subgroup G) (surviving : Y → Prop),
    DescentFamily B M index ϕ I N →
    (∀ q, connected q = B.centralizer (ϕ q) ⊓ N (index q)) →
    (∀ i, surviving i → (N i).relIndex (I i) = Nat.card {j // surviving j}) →
    ∀ p,
      Nat.card {q // B.IsConjugate M (ϕ p) (ϕ q)} *
          (connected p).relIndex (B.centralizer (ϕ p) ⊓ M) =
        (N (index p)).relIndex (I (index p)) ∧
      (surviving (index p) →
        Nat.card {q // surviving (index q) ∧ B.IsConjugate M (ϕ p) (ϕ q)} *
            (connected p).relIndex (B.centralizer (ϕ p) ⊓ M) =
          Nat.card {j // surviving j})

end Langlands.Endoscopy.Weighted
