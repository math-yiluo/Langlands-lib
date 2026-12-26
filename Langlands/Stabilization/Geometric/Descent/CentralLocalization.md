# Centrality in a rational localization fibre

Arthur, *A stable trace formula II. Global descent*, §1, pp. 11–12,
indexes (1.4) by rational semisimple classes of the quotient mapping
to the given local class. Proposition 2.1(a), §2, p. 18, distinguishes
labels whose semisimple part is noncentral. This module relates that
local distinction to the global classes in (1.4).

`RationalSS.Central` tests a representative for membership in the
scheme-theoretic centre. Conjugacy invariance makes this independent
of the representative. For an extension of characteristic-zero fields,
`central_onPoints_iff` detects centrality on any given component
localization. Indeed, the localization is extension of the rational
section followed by an isomorphism. The centre commutes with base change,
and the restricted section is the pullback of the original one. Flat
surjectivity of the map of spectra reflects centre membership on all
test schemes. This covers arbitrary extensions, including completions.

Over a number field, `central_localize_iff` applies this criterion to
each place in the finite set $S$. When $S$ is nonempty, one place
suffices for the reverse implication. When $S$ is empty the local test
is vacuous. For `p` a bounded lift of a rational class in the fibre,
`p.central_iff` therefore equates local centrality with the assertion
that if $S$ is nonempty then the quotient image of `p.s` is central.
In particular a noncentral local class excludes a central quotient
image for every such representative.
