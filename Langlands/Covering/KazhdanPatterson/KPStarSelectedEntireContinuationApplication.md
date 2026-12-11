# Entire regularization under the adelic application hypotheses

`KPStarSelectedEntireContinuationApplicationStatement` is the conditional
form of `KPStarSelectedEntireContinuationStatement` in which the measure on
the adeles and the coefficient character satisfy the conditions imposed on
them in the application.

## Statement

The proposition quantifies, at one universe level `u`, over the same data as
`KPStarSelectedEntireContinuationStatement`. These are a number field \(K\)
containing a primitive \(n\)-th root of unity, the parameter \(c\), the local
Steinberg kernel homomorphisms \(\rho\), level subgroups \(J\) equal to the
integral special linear groups at the tame places, splittings \(s\) over
them, the identification of the Steinberg defects with the
inverse place pairing (`hcoeff`), and the injectivity of the torus quotient
projection (`hTor`). They also include topological group structures on the
local covers in which the projections are local homeomorphisms and the lifted
levels are open at almost all places. Finally there are a homomorphism
\(\varepsilon : \mu_n(K) \to \mathbb C^\times\) and a measure \(\mu_{\mathbb A}\)
on the Borel \(\sigma\)-algebra of \(\mathbb A_K\). For all such data it
asserts

- if `IsCovolumeOneAdeleHaar μA`, that is, \(\mu_{\mathbb A}\) is an additive
  Haar measure and some fundamental domain of the principal adeles
  \(K \subset \mathbb A_K\) has measure one, and
- if \(\varepsilon\) is injective,

then `KPStarSelectedEntireContinuationStatement` holds for exactly these data,
with the same \(\varepsilon\) and \(\mu_{\mathbb A}\).

## Scope of the conclusion

The imported conclusion concerns a Kazhdan–Patterson Eisenstein character
\(\omega\), which restricts to \(\varepsilon\) on the coefficients, and a
compatible real exponent \(l\). It also fixes Hecke characters for the
positive root powers of \(\omega\), a local maximal abelian family with
compact star quotient, a star character and an invariant probability measure
on that quotient. Further data are a permutation \(w\), a compact-finite
section \(f\) in `kpEisensteinSections` for \(\omega\), and two elements
\(a, x\) of the restricted product of the local covers, where the image of
\(a\) in the adelic cover is the inverse of the rational lift of the
permutation matrix of \(w\). For these it provides a finite set
\(S_0\) of places with the following property. Let \(S \supseteq S_0\) be a
finite set of places outside which every place is tame and \(a\), \(x\) lie
in the lifted levels. Suppose that the star average \(\psi\) of \(f\) factors
as a function of the components at \(S\) times normalized spherical vectors
outside \(S\). Then the selected-place integral of \(\psi\), integrated
against the product of \(\mu_{\mathbb A}\) over the inversion coordinates
that are integral at the finite places outside \(S\), satisfies
`HasKPSelectedSphericalEntireContinuation`. Explicitly, for every
presentation of the archimedean components of the root-power Hecke
characters, its product with the reciprocal local L-factors of these
characters at the finite places of \(S\) and at all infinite places agrees,
on a right subchamber, with an entire function of the parameter.

## Origin of the two hypotheses

`KPStarUniformIntertwiningStatement`, proved as `kpStarUniformIntertwining`,
begins with four hypotheses on the fixed cover data:
`KPStarSelectedEntireContinuationStatement` for given \(\varepsilon\) and
\(\mu_{\mathbb A}\), `IsCovolumeOneAdeleHaar μA`, `Function.Injective ε` and
\(2 \le m + 1\). Given the second and third, the present proposition supplies
the first. The proposition is implied by
`KPStarSelectedEntireContinuationStatement` holding for all data, since it
only adds two hypotheses.

Both conditions are the normalizations of Kazhdan and Patterson,
[*Metaplectic forms*](https://doi.org/10.1007/BF02698770), Publ. Math. IHÉS
59 (1984). On p. 107, as in the local theory of §I.1, p. 57, they fix an
injective homomorphism \(\varepsilon : \mu_n(k) \to \mathbb C^\times\) and
consider only characters \(\omega\) with \(\omega \circ i = \varepsilon\). On
p. 109 the additive Haar measure on \(k_{\mathbb A}\) is the self-dual measure
for a character trivial on \(k\), for which \(k \backslash k_{\mathbb A}\) has
measure one (Weil, *Basic Number Theory*, Ch. VII, §2). The Lean condition
`IsCovolumeOneAdeleHaar` keeps only the Haar property and the covolume one;
it does not ask for self-duality or a product decomposition.

This file states the proposition and does not prove it.
