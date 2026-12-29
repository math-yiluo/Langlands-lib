# Transport of Weil measures for weighted unit rows

`Langlands.Stabilization.mwQuotientTransport` proves
[`MWQuotientTransportStatement`](MWQuotientTransport.md). The proof first
establishes invariance of the ambient measure. The common normalization of
the two stabilizers then determines the effect on the quotient measures.

## The product action

Fix an added finite place \(v\) and an adjoint point \(m\). Pull \(m\)
back along the structure map of the group scheme and let it act on the
identity morphism of that scheme. This gives an endomorphism \(b\).
Naturality of the action identifies its value at a rational point \(x\)
with \(b\circ x\), since the structure map composed with \(x\) is the
identity of the base. Thus `continuous_rationalPointMap` gives continuity
of the action. Applying the same argument to \(m^{-1}\) gives continuity
of the inverse.

The hypothesis `AdjointInnerHaarStatement` gives the pushforward identity
for each local Haar measure \(dg_v\). Continuity supplies measurability.
The local rational point groups are locally compact and second countable,
so the measures are sigma finite. By `measurePreserving_pi`, the product
automorphism \(a=\prod_v a_v\) preserves \(dg=\prod_v dg_v\). This step
uses no hypotheses on the units or their ambient volumes.

Now assume `Carries` and `OpenTarget` at every added place. The product
\(K'=\prod_v K'_v\) is open because there are finitely many places.
Injectivity of \(a_v\) and the image identity \(a_v(K_v)=K'_v\) give
\(a^{-1}(K')=K=\prod_v K_v\). Both directions of \(a\) are continuous
by the coordinatewise continuity proved above.

## The stabilizer and quotient measures

In `QuotientTransport.fromHaar`, let \(H,H'\) denote the subgroups of
the two rows. The condition \(a^{-1}(H')=H\) gives a topological group
isomorphism \(E:H\to H'\) by restriction. Write \(dh,dh'\) for the
subgroup Haar measures from the two `Row.WeilNormalized` hypotheses.
The open subset \(B=H'\cap K'\) of \(H'\) satisfies
\[
 E^{-1}(B)=H\cap K,\qquad
 dh(E^{-1}(B))\,c=1=dh'(B)\,c.
\]
The target subgroup is locally compact by closedness and inherits second
countability. `map_haar_of_unit_mul` therefore gives \(E_*dh=dh'\).
Indeed, multiplying the Haar proportionality identity on \(B\) by \(c\)
forces the proportionality factor to be one.

Let \(Q:H\backslash G\to H'\backslash G\) be the homeomorphism
`unitQuotientEquiv`, given by \(Hx\mapsto H'a(x)\). Write \(\nu,\nu'\)
for the quotient measures of the two rows. By `isCompatible_map_equiv`,
\(Q_*\nu\) satisfies the Weil formula with \(a_*dg=dg\) and
\(E_*dh=dh'\). The second row gives the same compatibility for \(\nu'\).
`IsCompatible.unique` for the closed subgroup \(H'\) yields
\(Q_*\nu=\nu'\).

The quotient measurable structures are Borel, so \(Q\) gives the required
measurable equivalence. Quotient induction extends the assumed weight
identity on representatives to every coset. Together with the given
identities for the element and discriminant, these facts supply all fields
of `Row.Transport`.
