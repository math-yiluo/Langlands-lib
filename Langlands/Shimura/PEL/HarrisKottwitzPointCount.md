# Kottwitz's point count for the Harris integral moduli problem

`HarrisKottwitzPointCountStatement` gives the count for the integral Harris
moduli scheme at a sufficiently small tame level \(U\) and a hyperspecial
level at \(p\). It uses the representing isomorphisms at \(U\) and at the
Hecke intersections \(W_g\) of a finite combination at \(U\). Write
\(\theta_{\mathrm{ref}}=\theta\circ\mathrm{conj}\). The integral trait
is at the place \(v\) induced by \(\theta_{\mathrm{ref}}\) at the
distinguished embedding of \(K\). Under the CM conjugation in the
generic-fibre comparison, this trait corresponds to the place induced by
\(\theta\) on the rational tower.

The test chart has the given hyperspecial subgroup. Its datum
`KottwitzLocal.TestDatum` uses \(\theta_{\mathrm{ref}}\) and the exponent
\(j_{\mathrm{ref}}=j[\kappa(v):\mathbf F_p]/f\), where \(f\) is the
reflex local degree. By `harrisReflexExtensionDegree` the division is
exact, so the extension degree for \(\phi_{j_{\mathrm{ref}}}\) is
\(j[\kappa(v):\mathbf F_p]\). At an inert CM prime in the rational-reflex
case, \(f=1\) and \(j_{\mathrm{ref}}=2j\). The extension and Frobenius
conventions are those in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
printed p. 662.

For each \(g\), the fixed points are geometric points \(y\) of the fibre at
level \(W_g\) with \(c_{1,g}(y)=\mathrm{Fr}_q^j(c_{2,g}(y))\), where
\(q=\#\kappa(v)\) and \(c_{1,g},c_{2,g}\) are the level maps.
`traitFixedPointSum` uses
`EtaleFrobeniusCorrespondenceLefschetz.fixedPointSum` with the level maps
and coefficient map pulled back from the trait. The \(q^j\)-power map on
the special fibre supplies the geometric Frobenius operator on the
coefficient trace. This is the correspondence convention of Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §16, printed pp. 429–434.

`PointCountLevelCoefficients` gives the coefficient diagram of the
irreducible algebraic representation by descent from the integral tame
Tate-frame refinements at \(U\). At the chosen place \(\lambda\) above
the coefficient prime \(\ell\ne p\), stage \(r\) uses the lattice modulo
\(\mathfrak m_\lambda^{r+1}\) over the complete DVR
\(\mathcal O_\lambda\). The closed-fibre diagram satisfies the
`IsLisseReductionSystem` hypothesis of the Lefschetz formula.
`traitFixedPointSum` uses this diagram and the closed-fibre restriction
of the same natural transformation that defines the correspondence on
the trait.

On each integral common refinement of \(W_g\) supplied by
`PointCountHeckeCoefficients`, the evaluations in the two lifted frames
identify \(u_g\) with the reductions of \(m_g\,\xi(g_\ell)\) on the
lattice. Here \(m_g=\ell^{e_g}\) is the `transportScalar`, which clears
the denominators of the local action. The trace with \(u_g\) is divided
by \(m_g\) in the coefficient field. The finite étale tame level maps,
the coefficient covers and the scaled stalk action follow Kottwitz,
J. Amer. Math. Soc. 5 (1992), §§5–6, printed pp. 391–393, and §16,
printed pp. 429–434. [Coefficient diagram and map](HarrisKottwitzPointCountCoefficients.md)

Write \(s\) for the finite set of ordinary representatives and \(w_g\)
for their coefficients in the completion at \(\lambda\), with complex
embedding \(\iota_\lambda\). The same representatives and weights give
the ordinary Hecke function \(h^p=\sum_{g\in s}\iota_\lambda(w_g)\,
1_{K^p g K^p}\) through `awayHeckeCombinationTest`. The correspondence
for \(g\) uses the frame transporter \(\operatorname{op}(g^{-1})\).
In the singleton case of weight \(1\), multiplying the identity by
\(\iota_\lambda(m_g)\) recovers the count with the original integral
coefficient map and the scaled double-coset test.

\[
\iota_\lambda\left(
  \sum_{g\in s}\frac{w_g}{m_g}
  \sum_{y\in\operatorname{Fix}(\mathrm{Fr}_q^j\circ c_g)}
    \operatorname{tr}(u_{g,y}\circ \mathrm{Fr}_{q,y}^j\mid L_{c_{1,g}(y)})
\right)
=
|\ker^1(\mathbf Q,G)|\,\tau(G)
\sum_{(\gamma_0;\gamma,\delta)}
  e(\gamma,\delta)\,O_\gamma(h^p)\,TO_\delta(\phi_{j_{\mathrm{ref}}})\,
  \operatorname{tr}\xi(\gamma_0)\,
  \operatorname{vol}(A_G(\mathbf R)^0\backslash I(\infty)(\mathbf R))^{-1}.
\]

`tripleRepresentative` chooses one member of each
`KottwitzTriple.EllipticClasses` class for the Frobenius extension of the
test datum. The proposition asserts finite support for the resulting
summand. The set of classes includes the triples outside condition (c)
of Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), p. 662. These contribute zero
by the vanishing of the twisted orbital integral of the test function.
The stable centralizer obstruction term for the division case vanishes
by §2, Lemma 2, printed p. 658 of that paper. The signed sum and \(\tau(G)\)
are the terms of (5.1), printed pp. 661–662. The factor
\(|\ker^1(\mathbf Q,G)|\) comes from counting on the full moduli scheme,
as in Kottwitz, J. Amer. Math. Soc. 5 (1992), §8, printed p. 400, and
(19.5)–(19.6), printed p. 442.

`HarrisKottwitzPointCountTerms` describes the orbital measures and signs.
`HarrisKottwitzPointCountMeasures` describes the measure whose rational
covolume gives \(\tau(G)\) and its relation to the product Haar measure
at the full level.
