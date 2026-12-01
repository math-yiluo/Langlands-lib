# Proof of the unipotent Bruhat cocycle identities

The theorem `bruhatUnipotentCocycle` proves
`BruhatUnipotentCocycleStatement.{u, v}`, at the universe levels of the
statement. Let \(q:W\to\mathrm{SL}_m(F)\) have central kernel, let
\(s\) be the Bruhat section `BruhatLiftData.sectionMap` of the lift data
\(L\), let \(\rho\) map the kernel to the commutative group \(A\), and let
\(\sigma\) = `L.factorCocycle ρ hq`, so that
\(\sigma(g,h)=\rho\bigl(s(g)s(h)s(gh)^{-1}\bigr)\). Throughout,
\(a,b\) are upper unipotent and \(g,h\in\mathrm{SL}_m(F)\).

## Part (a): \(\sigma(g,a)=\sigma(a,g)=1\)

The Library module `Langlands.Covering.KazhdanPatterson.BruhatSection`
proves that the section is equivariant under upper-unipotent elements:
`BruhatLiftData.sectionMap_mul_unipotent_right` gives
\(s(ga)=s(g)\,u(a)\) and `BruhatLiftData.sectionMap_mul_unipotent_left`
gives \(s(ag)=u(a)\,s(g)\), where \(u\) is the unipotent lift of \(L\).
`BruhatLiftData.sectionMap_unipotent`, in
`Langlands.Covering.KazhdanPatterson.BruhatCocycle`, gives
\(s(a)=u(a)\). The proof unfolds \(\sigma(g,a)\) to \(\rho\) of the
kernel element \(s(g)s(a)s(ga)^{-1}\), rewrites \(\rho(1)=1\), and
reduces by extensionality of the kernel subtype to the equality
\(s(g)\,u(a)\,\bigl(s(g)\,u(a)\bigr)^{-1}=1\) in \(W\). The case
\(\sigma(a,g)\) is the mirror image, with the left equivariance.

## Parts (b) and (c)

`CentralTwoCocycle.identity` states the normalized cocycle identity
\[
\sigma(xy,z)\,\sigma(x,y)=\sigma(y,z)\,\sigma(x,yz).
\]

For (b), \(\sigma(ag,hb)=\sigma(g,h)\), the proof uses it twice. At
\((x,y,z)=(a,g,hb)\) the factors \(\sigma(a,g)\) and \(\sigma(a,ghb)\)
are \(1\) by (a), leaving \(\sigma(ag,hb)=\sigma(g,hb)\). At
\((x,y,z)=(g,h,b)\) the factors \(\sigma(gh,b)\) and \(\sigma(h,b)\)
are \(1\) by (a), leaving \(\sigma(g,h)=\sigma(g,hb)\). Combining the
two equalities gives (b).

For (c), \(\sigma(ga,h)=\sigma(g,ah)\), the identity at
\((x,y,z)=(g,a,h)\) reads
\(\sigma(ga,h)\,\sigma(g,a)=\sigma(a,h)\,\sigma(g,ah)\), and
\(\sigma(g,a)=\sigma(a,h)=1\) by (a).

## Source

This follows the proof of Banks, Levy and Sepanski, *Block-compatible
metaplectic cocycles*, §2, Proposition 4(a)–(c), printed p. 143
(PDF p. 13). There the cocycle is defined by
\(\sigma(g,g')=s(g)s(g')s(gg')^{-1}\) (printed p. 142). Property (a)
follows from Lemma 3 (stated on printed p. 141, proved on p. 142),
which characterizes the section by
\(s(nmn')=s(n)s(m)s(n')\) for upper-unipotent \(n,n'\) and monomial
\(m\); (b) and (c) follow from (a) and the cocycle relation (2)
(printed p. 142). In the proof above the two equivariance theorems
play the role of Lemma 3.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
