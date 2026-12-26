# Proof of the bound over the zero Levi

`ellipticRestriction` proves `EllipticRestrictionStatement` by recovering
an action on the full Levi and applying `ellipticFibres`.

## Recovering the split character

Let \(a(Y)\) denote the exponential in the split component of the
parabolic pair, and write \(c(Y)=\exp(\nu(Y))\) for the scalar by which
it acts. The lift intertwines the actions at \(a(Y)\) and \(a(AY)\)
up to \(\omega(a(Y))\). Applying this equation to a nonzero vector and
cancelling its image under the unitary operator gives

\[
c(AY)=\omega(a(Y))c(Y).
\]

If \(AY=Y\), regularity puts \(a(Y)\) in the fixed split subgroup,
where normalization gives \(c(Y)=1\). Thus the ratio \(\chi\) of two
such characters is invariant under \(A\) and trivial on the fixed
subspace.

Suppose \(A^n=1\) for \(n>0\). For every \(Y\), put \(X=Y/n\).
The sum of \(A^i X\) for \(0\le i<n\) is fixed by \(A\), and
invariance and multiplicativity give

\[
1=\chi\left(\sum_{i=0}^{n-1} A^i X\right)=\chi(nX)=\chi(Y).
\]

This proves `NormalizerLift.OverZeroLevi.character_eq`. Dividing the
vector by the period avoids taking roots of character values.

## The finite union

For a full Levi element \(a\), the parabolic decomposition
`zeroLeviPart_mul_splitPartExp` expresses it as its zero Levi component
times the exponential of its split coordinate. In the common realization
of the zero Levi representation, its operator is therefore determined by
that representation and the split character. The two identifications
compose to a unitary equivalence for the full Levi, so `SameInducing`
holds with conjugating element one.

For each allowed action with nonempty fibre choose a section index in
that fibre. Every other index over the same action belongs to the finite
set given by `ellipticFibres` for the chosen representative. Taking the
union over the finite set of actions proves the bound.
