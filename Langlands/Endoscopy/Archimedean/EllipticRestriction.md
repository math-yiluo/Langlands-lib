# Normalization over the zero Levi

`EllipticRestrictionStatement` relates normalized elliptic representatives
as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.1.2, p. 429, to the discrete inducing data used in compact
type bounds in IV.3.4, pp. 461–462. The distinction matters because
restriction to the maximal compact subgroup in parabolic induction
forgets the exponent on the split component.

Fix a parabolic pair \(P\) of a real reductive group, and a Hilbert
representation \(\sigma\) of its zero Levi. For a lift \(p\),
`NormalizerLift.OverZeroLevi` asks that the full Levi of \(P\) be its
inducing group and that \(p\) be regular for \(P\). Its point acts on
the split component by the specified linear map \(A\) in exponential
coordinates. Its representation acts there by the scalars
\(\exp(\nu(Y))\), and the restriction to the zero Levi is unitarily
equivalent to \(\sigma\).

Let the twisting character be unitary. Fix a finite set of such maps
\(A\), each with a positive iterate equal to the identity. The theorem
has two conclusions.

* For fixed \(A\) in the set, two normalized elliptic lifts over these
  data have equal split characters.
* In any section of normalized elliptic lifts, only finitely many indices
  lie over these data as \(A\) ranges over the set and \(\nu\) varies
  freely.

The first conclusion follows because the ratio of two split characters
is invariant under \(A\) and trivial on its fixed subspace. Averaging
therefore removes the ambiguity in the split character. The full
inducing pair is then determined up to unitary equivalence, so the
ordinary Weyl stabilizer bound of `EllipticFibresStatement` applies for
each \(A\). The finite set of periodic actions is an input. This
formulation isolates the argument after fixing the parabolic and the
possible actions on its split component.
