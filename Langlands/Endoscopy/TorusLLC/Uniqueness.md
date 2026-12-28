# Uniqueness of the normalized correspondence

Fix $F$ of characteristic zero, a continuous map of topological groups
$\rho:W\to\operatorname{Gal}(\overline F/F)$ and reciprocity data $r$ satisfying
`IsWeilReciprocity ρ r`. The following results compare any two families $L,M$
satisfying `IsNormalizedTorusLLC ρ r`. They prove *at most one* such family
in each of the cases below. They do not give existence. The argument uses
surjectivity of the reciprocity maps and does not depend on the Frobenius
convention.

## Induced tori and the algebraically closed case

`normalized_induced_eq` works in the fundamental group coordinates of
`TorusLLC.FundamentalEquivalence`. To compare the two characters attached to
a parameter on an induced torus, `induced_character_ext` reduces to pulling
both back to single-field Weil restrictions. Naturality pulls the parameter
back by the same map. Every point of $\operatorname{Res}_{E/F}\mathbb G_m$
comes from some $r_E(w)$ since $r_E$ is surjective. The two evaluations are
then identical by `toTorusLaw_induced`.

For algebraically closed $F$ the torus splits after the identity base change.
`induced_of_algClosed` uses freeness of the character lattice of a split torus
and the trivial Galois action on it to exhibit a permuted basis. In particular
`normalized_algClosed_eq` follows by the induced case and the inverse coordinate
comparison `toTorusLaw_assign_symm`.

## Reduction to restriction of characters

`restrictRationalCharacter` pulls back continuous complex characters on rational
points by a morphism of tori. Its continuity assertion for the pullback uses
`continuous_rationalPointMap` in the affine rational point topology.

Suppose each $T$ has a morphism $i:T\to P$ to an induced torus for which
character restriction is surjective. Given a parameter $a$ on $T$, lift
$L_T(a)$ to a character of $P(F)$, then take a parameter $b$ giving this
character under $L_P$. By naturality $L_T(i^*b)=L_T(a)$, so $i^*b$ and $a$
represent the same class by `toTorusLaw_assign_eq_iff`. Thus $M_T(i^*b)=M_T(a)$
as well. The induced case gives $L_P(b)=M_P(b)$, hence equality after pullback.
`normalized_eq_of_restriction` transfers this equality back to cocharacter
coordinates. This proves uniqueness without a separate lifting theorem for
Weil cocycles.

## Nonarchimedean fields

For an embedding $f:A\to B$ of nonarchimedean commutative topological groups,
`extend_nonarch_character` extends any continuous complex character $\chi$ of $A$.
Its kernel is open by `isOpen_ker_of_continuous_complex_character`. By the
subspace topology there is an open subgroup $V$ of $B$ with $f^{-1}(V)$ in
this kernel. Descend $\chi$ to the image of $A$ in $B/V$ and extend to $B/V$
by `Topology.exists_complex_character_extension`, using divisibility of
$\mathbb C^\times$. The pullback is continuous since it is trivial on $V$.

For a closed subtorus over a nonarchimedean local field, `localFieldLinearTopology`
and van Dantzig's theorem give the open subgroup bases and
`isClosedEmbedding_rationalPointMap` supplies the embedding on points.
This gives `extend_subtorus_character` and `restrictCharacter_surjective`.
Finally `GroupScheme.inducedTorusResolution` gives a closed embedding of
any such torus in an induced torus in characteristic zero. Applying the
restriction argument proves `normalized_nonarch_eq`.
