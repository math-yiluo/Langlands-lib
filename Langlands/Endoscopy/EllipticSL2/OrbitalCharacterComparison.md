# Character products of elliptic SL₂ orbital transfers

`realTransfer_orbitalCharacterComparison` and `padicTransfer_orbitalCharacterComparison`
compare the ordinary, genuine and auxiliary transfers of the **same** group test.
The real input belongs to `RealSheets.groupTests` and the nonarchimedean input is
Schwartz–Bruhat on SL₂ over a p-adic field. The quadratic parameter \(d\) is a
nonsquare. Fix Haar measures \(\mu,dt\) on the group and the norm-one torus,
a non-norm \(u\), and compatible quotient measures `m` on the two rational
orbits over each regular point. All three [orbital equations](Transfer.md) use `m`.

## The comparison

Write \(g,\phi,A\) for the ordinary, genuine and auxiliary transfers. Take a
continuous twist \(\rho\) on \(E^\times\), any χ-datum \(\chi\), and a torus
parameter \(\theta\) with
\(\operatorname{rootParameter}(\chi)(x)\,\theta(x/\bar x)=1\).
The classical scale \(s\) is arbitrary. For a genuine character \(\xi\) let
\(\eta=\texttt{characterComparison}(\xi)\), with the twist \(\rho\) understood.
At a pair \((y,p)\) with \(y/\bar y=\operatorname{pr}(p)=z\) regular,
`OrbitalCharacterComparison` gives

\[
  A(y)\eta(y) = \phi(p)\xi(p)
  = \kappa(t)\,\operatorname{baseFactor}(v,L,z)\,D(z)\,\xi(\operatorname{rootSection}(z)).
\]

Here \(t\) is the pinning scale. The real specialization uses absolute value,
`realLambda a` and [the real κ-orbital integral](RealTateIntegral.md).
The p-adic specialization uses the residue-normalized absolute value,
`padicLambda d ψ` and [the local κ-orbital integral](TateIntegral.md).
In each case \(D\) uses the indicated embedding of the quadratic algebra into
the chosen closure and the very same `m`.

The product on the left descends to the quotient by scalar units. Its integral
for `auxiliaryQuotientMeasure dt` equals that of \(\phi\xi\) for
`rootCoverMeasure dt hl`, and both equal the integral of \(g\) times the
restriction of \(\xi\) along the section, with measure \(dt\). The character
is multiplied directly, with no complex conjugation. Both comparison products
are integrable. The [cover measure](ComparisonMeasure.md) uses probability
on the sign kernel.

## Derivation

This is a consequence of the elliptic factor in Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, in the
quadratic model of the cover comparison of *Covers of reductive groups and
functoriality*, Proposition 4.5.1 and Remark 4.5.2. The simultaneous integral
identity is derived here. `orbitalCharacterComparison_of_transfers` lifts
the ordinary equation by `transfersRoot_iff` and `transfersAuxiliary_iff`.
The comparison characters cancel by `comparison_product`, and the two signs
cancel by `genuineCharacterProduct_section`. Continuity of the lifted tests
gives integrability on the compact groups. `integral_characterComparison`
and `integral_genuineEquiv` give the integrals. The specializations use the
ordinary transfer equation and its cohomological form to identify \(D\).
