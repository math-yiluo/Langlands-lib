# The regular Harris point count in covolume form

`HarrisKottwitzRegularPointCountStatement` gives the regular-support form of
`HarrisKottwitzPointCountStatement` for the integral Harris CM tower. Its
left side is the same weighted sum of Frobenius-twisted fixed-point traces
with model Frobenius exponent \(j\). Each stalk sum is divided by the
coefficient map's `transportScalar`. The auxiliary chart and the place
above \(q_0\ne p\) test the support of `awayHeckeCombinationTest`, after the
Hecke weights on repeated double cosets have been added. The triple sum
uses the regular elliptic classes for the Frobenius extension of the
count datum in §2 of `notes/harris/kottwitz-lefschetz-side-programme.md`.
This datum uses the conjugated embedding
\(\theta_{\mathrm{reflex}}=\theta\circ\mathrm{conj}\) and the exponent
`jReflex` obtained from the inertia degree at the reflex place and the
local degree of the Hodge function.

The ambient Haar measure away from \(p\) assigns mass one to the ordinary
subgroup of the tame level. The Haar measure on the extension-field group
assigns mass one to the extension subgroup of the spherical test.
These normalizations and counting measure on the rational centralizer
are specified in Kottwitz, *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. 5 (1992), §16, pp. 432–433.

`RegularTripleOrbitalData.away` and `.atP` choose Haar measures on the
ordinary and twisted centralizers and use the compatible orbital quotient
measures for the ordinary and twisted orbital integrals. At each place
away from \(p\) the transport from the rational centralizer is restriction
of conjugation carrying the rational entry to the away component over an
algebraic closure. At \(p\) the conjugation carries the rational entry to
the norm of the twisted entry in the geometric group. The resulting
centralizer identifications are independent of the conjugator because the
regular geometric centralizer is commutative.

`FiniteCentralizerHaar` records the pullbacks of the two centralizer
measures to the \(p\) and prime-to-\(p\) factors of the rational torus.
Its `product` uses `splitFiniteAmbientMeasure` to carry their product to
the finite adelic group. `FiniteCentralizerQuotient` uses that measure,
counting measure on the rational diagonal, and the compatible quotient
measure for the Weil integral formula. Its finite total mass is the
covolume. `RegularStableCentralizerMeasures.ofTriple` uses the same
finite Haar and quotient measure for the geometric side. Each count
summand is the relative Hasse-kernel cardinality times this covolume, the
ordinary and twisted orbital integrals, and the coefficient character at
the rational entry. The cardinality of the Hasse kernel of the ambient
group multiplies the finite sum.

The coefficient and the finite centralizer measure are from Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
5 (1992), §19, (19.2)–(19.5), pp. 441–442. The Shimura variety trace and
Hecke conventions are those of Kottwitz, *On the \(\ell\)-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), (5.1), pp. 661–662. The regular centralizer is a torus, so
the finite centralizer signs in the count are trivial.
