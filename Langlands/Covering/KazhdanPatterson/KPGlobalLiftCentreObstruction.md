# Twisting a global lift without changing the finite-place identities

`Langlands.KazhdanPatterson.kpGlobalLiftCentreObstruction` proves
`KPGlobalLiftCentreObstructionStatement`. This is a conditional consequence of the
Library's definitions. It takes the whole input of `KPGlobalLiftStatement` and a
character with the specified properties as hypotheses. It constructs neither the
cuspidal realization nor the character.

## Local calculation

`IsKPCharacterLift.twist_of_pow_eq_one` pulls back a character $\xi$ of the ordinary
group to the extension by its projection. The kernel is open by continuity of the
projection for the local splitting data. A twist preserves irreducibility and
admissibility by `isIrreducible_twist_iff` and `isAdmissible_twist_iff`. It leaves
the action of the coefficient group unchanged.

At $x^*$ the pulled-back character is $\xi(x^n)=1$. Intersect a neighbourhood
representing the original character value with the open kernel. For tests supported
there, the weighted test is the original test. Thus
`Character.distribution_twist_weightedTest` proves the same character value for
the twist on that smaller neighbourhood. All terms on the ordinary side of the
identity are unchanged.

## The quotient and its irreducible subspaces

Triviality on the automorphic subgroup allows the unitary character $\chi$ to
descend continuously to the left quotient. `exists_multiplication_isometry` uses
`Global.l2Multiplication` with this function. Equality of pointwise norms almost
everywhere makes multiplication an isometry $U$. The measure-preserving property
of each right translation lets us pull back almost-everywhere equalities, giving
$$
 R(g) U x = \chi(g) U (R(g)x).
$$

`irreducible_map` shows that $U(V)$ is closed since $U$ is an isometry of a
complete space. A closed invariant subspace of $U(V)$ pulls back to one of $V$,
since the scalar in the displayed formula is invertible. This proves irreducibility
of the image. `discrete_map` checks genuineness using triviality on the coefficient
group. For a central $z$ with $\chi(z)\ne1$, the restriction of $R(z)$ to $V$
is scalar by `Archimedean.exists_eq_scalar_of_unitary_commute`. If $U(V)=V$,
the displayed formula for $g=z$ forces $\chi(z)=1$ by evaluating on a nonzero
vector and using norm preservation. This is `map_ne_of_central`.

## Local components and the contradiction

`isotypic_map` postcomposes local intertwiners with $U$. The new intertwiners act
on the twisted local representation. Injectivity preserves a nonzero map and
continuity carries the closure of the sum of ranges into the closure of the new
sum. Together with the local calculation this gives `global_lift_map` at each
finite place.

`elliptic_of_lift` compares the ordinary representation in a lift with the
prescribed irreducible essentially square-integrable component. Pullback along
the isomorphism of completion models preserves irreducibility by surjectivity.
A nonzero intertwiner from the prescribed component into the cuspidal realization
is injective. By `CompactSplitting.isotypicPart_comap_of_injective` the isotypic
part for the ordinary representation in the lift pulls back to the whole
prescribed component. Some intertwiner between the two irreducibles must therefore
be nonzero, hence bijective. Surjectivity on the groups gives equivalence before
pullback, so essential square-integrability transfers.

Assuming `KPGlobalLiftStatement` supplies $V$. Its image $U(V)$ lifts at every
finite place and is elliptic at the first two distinguished places, so uniqueness
forces $U(V)=V$, contradicting `map_ne_of_central`.
