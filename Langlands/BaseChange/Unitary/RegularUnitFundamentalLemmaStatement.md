# The regular unit fundamental lemma for unramified unitary data

`UnramifiedUnitaryRegularUnitFundamentalLemma` is a proposition about
every `UnramifiedUnitaryDatum n` and every regular semisimple
\(\gamma\in G\). Write \(H=R^\times\), \(\vartheta(g)=\theta(g)^{-1}\),
and \(G=H^\vartheta\). The representative sets are formed from
\[
\begin{aligned}
X_s &= \{x\in G : x=h\gamma h^{-1}\ \text{for some }h\in H\},\\
Y_s &= \{\delta\in H : \delta\vartheta(\delta)=h\gamma h^{-1}\
                       \text{for some }h\in H\}.
\end{aligned}
\]
The proposition asserts existence of finite representative families
`ConjugacyRepresentatives` for the ordinary classes in \(X_s\) and
twisted classes in \(Y_s\). The twisted action uses
\(\delta\mapsto h^{-1}\delta\vartheta(h)\).

For any such families it quantifies over right-invariant ambient Haar
measures of volume one on \(K_G\) and \(K_H\). The
`RegularOrbitalMeasures` give Haar measures on the representative
centralizers and compatible measures on the left coset spaces.
The representative centralizer measures are images of a single Haar
measure on \(G_\gamma\) under the indicated conjugations. Under these
hypotheses the orbit functions of \(1_{K_G}\) and \(1_{K_H}\) are
integrable, and
\[
  \sum_{x\ \mathrm{represented}} O_x(1_{K_G}) =
  \sum_{\delta\ \mathrm{represented}} TO_\delta(1_{K_H}).
\]
Both orbit functions and integrals use the Library's twisted definitions,
with the identity twist on \(G\). The measure and integral conventions
specialize Kottwitz's matching statement and his comparison of the
centralizer measures. At the regular elements the ordinary and twisted
centralizers are tori and the signs are one.
[Kottwitz, *Base change for unit elements of Hecke algebras*, pp. 238–240 and §1, Theorem and Corollary, pp. 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/)

## Conjugacy and centralizer measures

On each fixed-index factor the unitary group becomes general linear
over the quadratic field. Its geometric regular conjugacy class is
determined by the characteristic polynomial there. A matrix with
separable characteristic polynomial is cyclic, so equality of those
polynomials already gives conjugacy over the component field by
companion form. On an exchanged pair the fixed group is a graph of
an isomorphism of general linear groups. Conjugacy of either projection
then gives conjugacy of both. It follows that \(X_s\) is the stable
class of \(\gamma\) and \(Y_s\) is the stable twisted norm fibre,
component by component. See Kottwitz, *Rational conjugacy classes in
reductive groups* (1982), §5, pp. 799–803, for the definition of the
stable norm and projection from the twisted centralizer.

The maps `centralizerConj` and `twistedCentralizerConj` implement
conjugation by \(h\) on the actual subgroups as continuous group
isomorphisms. Two choices sending \(\gamma\) to the same element
differ on the right by a member of its ambient centralizer. This
centralizer is commutative by regularity, so both choices give the
same conjugation on \(G_\gamma\) and the same pushforward measure.
The same argument after scalar extension compares an ambient
conjugator in \(H\) with the conjugator over the completed maximal
unramified extension in Kottwitz's correspondence. Both transport
centralizer measures by the same map. See Kottwitz (1982), Lemmas 5.4
and 5.8, pp. 802–805, and Kottwitz (1986), pp. 242–244.

## Regular elements are norms

The ordinary centralizer algebra \(P\) of \(\gamma\) in \(R\) is a
product of finite étale algebras over the component fields, each
generated there by the component of \(\gamma\). The involution
restricts to \(P\), since it sends \(\gamma\) to \(\gamma^{-1}\).
At a field factor of \(P\) fixed by the involution, the restriction is
nontrivial because it extends the conjugation on the corresponding
component field of \(R\). Since \(\gamma\theta(\gamma)=1\), Hilbert's
Theorem 90 gives \(\gamma=d\theta(d)^{-1}\) on each such factor. On
a pair of exchanged field factors, this formula follows by taking
\(d=(a,1)\) for the norm-one element \((a,a^{-1})\) in coordinates
where the involution is the swap. Thus \(d\in P^\times\subset H\)
has \(N(d)=\gamma\). This makes the vanishing clause for ordinary
stable classes outside the norm image vacuous for the quantified
\(\gamma\). See Serre, *Local Fields*, Ch. X, §1, Proposition 2,
p. 150, and its corollary, p. 151, and Kottwitz (1986), p. 239.

## The two component types

- With a single fixed index, \(G\) is the unramified unitary group
  for the integral Hermitian model and \(H\) is \(\mathrm{GL}_n\)
  over the unramified quadratic extension. The derived group of
  the unitary group is simply connected. The levels and measures
  are those of Kottwitz's hyperspecial case.
- With a single exchanged pair, identify the two fields with \(F\).
  Applying the adjoint-inverse identification to one component makes
  the twist on \(H=\mathrm{GL}_n(F)\times\mathrm{GL}_n(F)\) the swap
  and makes \(G\) diagonal. It carries the levels to the pair and
  diagonal of \(\mathrm{GL}_n(\mathcal O_F)\). The norm takes
  \((a,b)\) to \((ab,ba)\). The twisted centralizer at \((a,b)\) is
  the graph \(u\mapsto b u b^{-1}\) for \(u\) in the centralizer of
  \(ab\), since the equations are \(av=ua\) and \(bu=vb\).
  The twisted conjugate \((ab,1)\) has the diagonal centralizer
  \(\{(u,u):u\text{ centralizes }ab\}\).

For a finite product the representative classes and their centralizers
are products, and the orbital integrals of the product indicators
factor under the volume-one and transported measure conventions.
The index family with an involution expresses these two component
types uniformly and retains the coordinatewise groups and levels.

## Place in the unitary base change design

The datum and this proposition form item U2 of the unitary stable base
change design in
`notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md`.
The proof route uses the fixed-point correspondence (U3) and Lang
surjectivity on integral points of the completed unramified extension
(U4) to obtain the local identity (U5). Transport of the chart Haar
measures (U6) and identification of the chart groups and levels with
this datum (U7) give the reduction of the chart statement to U2.
