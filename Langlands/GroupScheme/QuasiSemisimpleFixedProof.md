# Maximal tori in the neutral fixed group

`Langlands.GroupScheme.quasiSemisimpleFixed` proves
`QuasiSemisimpleFixedStatement`. The geometric assertions are those of
Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255
(1999), §1.1, Theorem 1.1.A (1), (3) and (4), p. 13, attributed there to
Steinberg, *Endomorphisms of linear algebraic groups* (1968), §§8–9.
The proof obtains the centralizer conclusion directly from a regular
cocharacter.

Let \(a\) preserve a Borel pair \((B,T)\) of \(G\). Write \(C\) for the
closed subgroup representing its fixed points and \(H=C^\circ\).
The closed immersion into \(G\) gives affineness and local finite type
for \(C\). Cartier's theorem `affineCartierSmooth` gives smoothness in
characteristic zero. Since \(a\) preserves \(T\), `fixedNeutralReductive`
now gives connected reductivity of \(H\).

## A fixed regular cocharacter

`QuasiSemisimpleFixed.exists_fixed_cocharacter` constructs the automorphism
of \(T\) induced by \(a\) using the equality of the two represented
subgroup functors. Over the algebraically closed field \(T\) is split.
By `regularCocharacterBorel`, a regular cocharacter \(\nu\) of \(T\)
defines \(B\) as its dynamic parabolic. Choose a reduced root datum of
\((G,T)\) and the base of indecomposable roots positive on \(\nu\).
Positivity for this base agrees with the strict sign of the pairing
against \(\nu\).

Stability of \(B\) gives equality of the dynamic parabolic with its
pullback by \(a^{-1}\). Thus `borelCompatibleRootDatumComparison` gives
a root datum equivalence preserving the base. Its map on cocharacters
is postcomposition with the induced automorphism of \(T\). It fixes
the sum \(\mu\) of the positive coroots by
`BasedBorelExponent.positiveCorootSum_coweightMap`. This sum pairs with
each root as twice its height, hence is regular. Its composite \(z\)
into \(G\) is fixed and `centralizer_comp_eq_range_of_isRegular` gives
\(Z_G(z)=T\). This construction works even for an infinite-order action
on the central torus.

## The centralizer of any maximal torus of the fixed component

The fixed cocharacter \(z\) lifts to \(C\) by representability, then to
\(H\) by connectedness of the multiplicative group. For a maximal torus
\(S\) of \(H\), `QuasiSemisimpleFixed.centralizer_of_regular` conjugates
this lift in \(H\) into \(S\). The resulting cocharacter in \(G\) has
centralizer a conjugate \(T'\) of \(T\), by transport of the dynamic
centralizer under the inner automorphism. Since the cocharacter factors
through \(S\),
\[
  S \ \subseteq\ Z_G(S) \ \subseteq\ T'.
\]
The first inclusion uses commutativity of \(S\). The resulting
factorization of \(S\) through the commutative group \(T'\) gives the
reverse inclusion \(T'\subseteq Z_G(S)\). All these inclusions hold on
arbitrary test schemes. Consequently the conjugate maximal torus
represents the required centralizer.
