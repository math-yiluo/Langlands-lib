# The Laumon–Deligne count from Laumon's ℓ-adic rank shift

This module derives the Laumon–Deligne count
`Langlands.Henniart.LaumonDeligneCountStatement` from Laumon's
twist-equivariant rank shift of \(\ell\)-adic Swan strata,
`Langlands.Henniart.LaumonLadicTwistBijectionStatement`. The rank
shift is a premise of every result here that uses it; the module does
not prove it. The comparison of \(\ell\)-adic and complex Weil classes
and the close-fields comparison are used as theorems of the Library.

## Equivalences of refined strata

Let \(K\) be a nonarchimedean local field with a separably closed
separable closure \(\Omega\), let \(\ell\) be a prime that is nonzero
in the residue field, and let \(\iota\) embed the \(\ell\)-adic
coefficients into \(\mathbb C\). For rank \(k+1\), Swan exponent \(s\)
and torsion number \(f\),
`LocalNumerical.ladicWeilRefinedStratumEquiv` identifies the
\(\ell\)-adic refined stratum with the complex Weil refined stratum.
It restricts the orbit equivalence `ladicWeilOrbitEquiv`, built from
the transport theorem `ladicWeilTransport`, to the \(\ell\)-adic
stratum; `ladicWeilOrbitEquiv_image_refinedStratum` says that the
image is the Weil stratum.

Given a bijection \(\Phi\) between the \(\ell\)-adic classes of Swan
exponent \(s\) in ranks \(r+1\) and \(r'+1\) that commutes with every
unramified twist,
`LocalNumerical.weilRefinedStratumEquivOfLadicTwistEquiv` is the
equivalence of the complex Weil refined strata of those two ranks at
torsion number \(f\). It is the composite of the inverse of the
previous equivalence in rank \(r+1\), the \(\ell\)-adic stratum
equivalence `ladicRefinedStratumEquiv` attached to \(\Phi\), and the
previous equivalence in rank \(r'+1\).

## Laurent-series fields

Let \(\mathbb k\) be a finite field, \(X=\mathbb k((t))\) and
\(\Omega\) the separable closure of \(X\). Assume Laumon's rank shift.
`nonempty_laurentWeilRefinedStratumShiftEquiv` chooses a prime
\(\ell\) larger than the characteristic of \(\mathbb k\) and a field
isomorphism between the \(\ell\)-adic coefficients and \(\mathbb C\),
takes the bijection \(\Phi\) that the premise supplies for
\((k,s)\) with \(s\ge 1\), and applies the construction above with
\(r=k\), \(r'=k+s\). The definition
`laurentWeilRefinedStratumShiftEquiv` is a choice of such an
equivalence

\[
W_X(k+1,s,f)\simeq W_X(k+s+1,s,f),
\]

for every \(f\). Taking extended cardinalities gives
`laumonNumerical_of_ladicTwistBijection`, the implication from the
rank shift to `LaumonNumericalStatement`. The latter restricts \(f\)
to divisors of \(\gcd(d+1,s)\); the equivalence needs no such
restriction.

## p-adic fields

Let \(F\) be a p-adic field with absolute ramification index \(e\) and
let \(X\) be the Laurent-series field over its residue field. If
\(s<(k+1)e\), then also \(s<(k+s+1)e\)
(`lt_shift_mul_ramificationIndex`), so
`closeFieldsWeilRefinedStratumEquiv` applies in ranks \(k+1\) and
\(k+s+1\). For \(1\le s<(k+1)e\),
`padicWeilRefinedStratumShiftEquiv` is the composite

\[
W_F(k+1,s,f)\simeq W_X(k+1,s,f)\simeq W_X(k+s+1,s,f)\simeq
W_F(k+s+1,s,f),
\]

and `padicWeilRefinedStratum_encard_shift` is the resulting equality
of extended cardinalities at every torsion number.

`laumonDeligneCount_of_laumonNumerical` proves
`LaumonNumericalStatement → LaumonDeligneCountStatement`: the
torsion-number-one count comparison
`closeFieldsWeilTwistIrreducibleCount` in ranks \(k+1\) and
\(k+s+1\) carries the equal-characteristic equality
\(T_X(k+1,s)=T_X(k+s+1,s)\) to \(F\). Composing with the previous
implication gives `laumonDeligneCount_of_ladicTwistBijection`:

\[
\texttt{LaumonLadicTwistBijectionStatement}\ \Longrightarrow\
T_F(d,s)=T_F(d+s,s)\quad\text{for } 1\le s<d\,e .
\]

## Sources

The equal-characteristic rank shift on unramified-twist orbits is the
bijection between \(\mathcal G^0_K(d,s)\) and
\(\mathcal G^0_K(d+s,s)\) of Henniart, `henniart-1988-numerical`,
SHA-256
`3de93884b6c4b26106d614e648cfb7f293f9f40a66ef352c0751e222a602f25c`,
§4.3, printed pp. 510–511 (PDF pp. 15–16); the passage between
\(\ell\)-adic and complex classes is §§4.1–4.2, printed pp. 509–510,
and the close-fields comparison is §5.1, printed p. 512. The statement
for p-adic fields and its proof by applying the close-fields
comparison in ranks \(d\) and \(d+s\) is Proposition `prop:LD` of
`operator-numerical-llc-route-2026-11-16`, directory SHA-256
`faece16e4d4722c37c1ba0e7ebba30a11d94b64639f20f19a6aa7ccff3faba3f`,
`numerical-LLC-route.tex`, lines 819–830. Both sources state the
equality of counts; the equivalences of strata at each torsion number
are the form in which this module records the same argument.

[Laumon–Deligne count](HenniartLaumonDeligneStatement.md) ·
[Laumon's numerical statement](HenniartLaumonNumericalStatement.md) ·
[ℓ-adic statements](HenniartLadicStatement.md) ·
[Orbit equivalence](HenniartLadicWeilOrbitEquiv.md) ·
[Refined ℓ-adic orbit equivalence](HenniartLaumonRefinedOrbitEquiv.md) ·
[Close fields](HenniartCloseFieldsWeilStrata.md)
