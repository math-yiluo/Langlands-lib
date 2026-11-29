# The frame polynomial in Harris's unramified chart

For the signature of `HarrisSignatureCharts`, use the normalized Satake
lift of the ordinary local component. Let `f` be the least positive
power of the chosen geometric Frobenius that preserves
`H.hodgeFunction`, and let `d` be the Shimura dimension. Write `s² = p`,
`a` for the pairing of the lift with the Frobenius norm of the common
Harris weight, and `β_j` for the ordinary normalized base-change
parameter at the place of the distinguished embedding. Then
`harrisFrameFrobeniusRoot` gives

\[
   s^{fd}\bigl(a\,\beta_j^{\,f/f_v}\bigr)^{-1},
\]

where `f_v` is the inertia degree of that place. These units, with their
multiplicities, are the roots of the right-frame Kottwitz polynomial by
`kottwitzFramePolynomialOf_harrisCharts`. The hypotheses are `n ≥ 3`
and the existing Frobenius orbit and period conditions of
`KottwitzHarrisComparison`.

At Kottwitz's good primes the reflex completion is unramified, and `f`
equals its degree over \(\mathbf Q_p\). The stabilizer of the Hodge
function fixes the reflex field. In the unramified completion the first
positive Frobenius power in that stabilizer is the degree. The
characteristic polynomial calculation uses the Hodge-function period
under the stated chart hypotheses. [Reflex degree and Frobenius period](KottwitzDualGroup.md#the-degree-f_v).

The proof uses the original basis formula from `KottwitzHarrisComparison`.
The inverse of the normalized operator acts on each basis vector by the
inverse unit. Scaling by `s^(2fd)` gives the inverse torus weight with
the original positive Tate factor. For the Harris signature the basis
vectors correspond to `j : Fin n`, and the basis weight is the sum of
the common weight and the corresponding position weight. The rational
cocharacter norm and the normalized lift evaluate the position weight
as `β_j^(f/f_v)`.

The inverse in this formula matters for Harris's association in
Theorem 5.7(i)–(ii). Part (i) takes the Galois dual of the twisted
cohomological representation. Geometric Frobenius on the dual inverts
the chart roots again, returning the direction of the ordinary
base-change parameters. Identifying the remaining scalar with the
scalar avatar in that theorem is a separate comparison. See Harris,
*Galois properties of cohomological automorphic forms on GL(n)*, Theorem
5.7(i)–(ii), pp. 313–314.

For the normalized Weil operator and the geometric Frobenius convention
see Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, §1, pp. 655–657. The extreme-weight convention and
unramified base-change power trace are in Kottwitz, *Shimura varieties
and twisted orbital integrals*, §2.1–2.2, pp. 294–295. The explicit
Harris-signature position weights follow the calculation in
`KottwitzHarrisComparison`. [Transported polynomial](KottwitzFramePolynomial.md).
