# Invariants of a normal subgroup in a coinduced module

Module `Langlands.Correspondence.Laumon.CoinducedActionInvariants`.

For a group homomorphism `j : H →* G` and an action `N` of `H` on an abelian group,
`coinducedAction j N` (module `Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`)
is the action of `G` by right translation, `(g • F)(x) = F(x g)`, on the functions `F : G → N`
with `F (j h * x) = h • F x`. This module counts its invariants under a normal subgroup.

## Main results

```lean
theorem Langlands.Henniart.Laumon.natCard_invariants_coinducedAction
    {G : Type u} {H : Type w} [Group G] [Group H]
    (j : H →* G) (N : Action AddCommGrpCat.{v} H) (Q : Subgroup G) [Q.Normal]
    [(j.range ⊔ Q).FiniteIndex] :
    Nat.card {F : (coinducedAction j N).V //
        ∀ g ∈ Q, ((coinducedAction j N).ρ g).asHom.hom F = F} =
      Nat.card {n : N.V // ∀ x ∈ Q.comap j, (N.ρ x).asHom.hom n = n} ^
        (j.range ⊔ Q).index
```

For a normal subgroup `Q` of `G` such that `S = j(H) Q` has finite index,
`|CoInd(N)^Q| = |N^{j⁻¹ Q}| ^ [G : j(H) Q]`. Both sides are natural-number cardinalities
(`Nat.card`, which is `0` for an infinite type), so the identity also holds when `N` is
infinite.

```lean
theorem Langlands.Henniart.Laumon.natCard_coinducedAction
    {G : Type u} {H : Type w} [Group G] [Group H]
    (j : H →* G) (N : Action AddCommGrpCat.{v} H) (hj : Function.Injective j)
    [j.range.FiniteIndex] :
    Nat.card (coinducedAction j N).V = Nat.card N.V ^ j.range.index
```

The theorem `natCard_coinducedAction` in `CardinalSwanInduction` gives the total cardinality.
For injective `j` whose range has finite index, `|CoInd N| = |N| ^ [G : j(H)]`: the case
`Q = ⊥` of the first theorem, since `j⁻¹ ⊥` is trivial.

## Proof

The auxiliary declarations are in the namespace `Langlands.Henniart.Laumon.CoinducedInvariants`.

- `Cosets j Q` is the type of right cosets `S g` (the quotient by `QuotientGroup.rightRel S`),
  and `rep j Q g` the chosen representative (`Quotient.out`) of the coset of `g`.
  `natCard_cosets` identifies its cardinality with `[G : S]` through
  `QuotientGroup.quotientRightRelEquivQuotientLeftRel`.
- `exists_decomposition`: every `g` is `j h * q * rep g` with `h : H` and `q ∈ Q`; `decompH`
  chooses `h`. Because `Q` is normal, `j(H) Q = S` as a set.
- `ρ_eq_of_mul_eq`: if `j h * q = j h' * q'` with `q, q' ∈ Q`, then `h` and `h'` act in the same
  way on the vectors of `N` fixed by `j⁻¹ Q` (`h⁻¹ h'` lies in `j⁻¹ Q`).
- For a `Q`-invariant coinduced function `F` (type `FixedCoind j N Q`):
  `FixedCoind.apply_mul` gives `F (x q) = F x` for `q ∈ Q`; `FixedCoind.apply_eq` gives
  `F g = h • F (rep g)` for the chosen decomposition; and `FixedCoind.apply_rep_mem` shows that
  every value `F g` is fixed by `j⁻¹ Q` (for `x ∈ j⁻¹ Q`, `j x` lies in `Q`, which is normal, so
  `x • F g = F (j x * g) = F (g * (g⁻¹ (j x) g)) = F g`).
- `restrictReps` sends `F` to its values at the representatives, a function from `Cosets j Q` to
  `FixedComap j N Q`, the vectors of `N` fixed by `j⁻¹ Q`. It is injective by `apply_eq`
  (`restrictReps_injective`). `extendReps` is a right inverse: given values `a`, it defines
  `F g = decompH g • a (coset of g)`, which is well defined on `FixedComap` by `ρ_eq_of_mul_eq`,
  satisfies the coinduction condition, and is `Q`-invariant (`restrictReps_extendReps`).
- So `restrictReps` is a bijection (`restrictReps_bijective`) and
  `|CoInd(N)^Q| = |FixedComap| ^ |Cosets j Q|` by `Nat.card_fun`.

The supporting lemmas `coinducedTranslate_apply` (the action is right translation) and
`ρ_mul_apply` (the action of a product, elementwise) are stated for use in other modules as well.

## Sources

This is the part of Mackey's formula for the restriction of an induced representation to a
subgroup that concerns invariants: Serre, *Linear Representations of Finite Groups*, GTM 42,
Springer, 1977 (`serre-1977-linear-representations`), §7.3, Proposition 22, printed p. 58,
gives `Res_K Ind_H^G W = ⊕_{s ∈ K\G/H} Ind_{H_s}^K (W^s)` with `H_s = K ∩ s H s⁻¹`. For a
normal subgroup `K = Q` the double cosets `Q s H` are the cosets `s Q H` of the subgroup
`Q H`, there are `[G : Q H]` of them, and the invariants of `Q` in the summand of `s` are the invariants of
`H_s = s (Q ∩ H) s⁻¹` in `W^s`, that is, of `Q ∩ H` in `W`. The module counts these invariants
directly for actions of groups on abelian groups, without linear algebra and for any
homomorphism `j`, so that the count applies to finite torsion modules.
