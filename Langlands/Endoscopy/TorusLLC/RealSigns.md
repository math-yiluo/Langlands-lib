# Signs that are norms on a real torus

Let \(T\) be a real torus, \(\Omega=\overline{\mathbb R}\), and
\(\sigma\) the image of \(j\) in the absolute Galois group. Write \(X,Y\)
for the character and cocharacter lattices of \(T_\Omega\). On its
\(\Omega\)-points write \(g\) for complex conjugation, \(N(y)=y g(y)\)
and \(e(v)=v(-1)\). These are `realConj`, `realNorm` and `realSign`.
The last map uses the multiplicative type tag on \(Y\).

`realSign_norm_lift` proves that if \(\sigma v=v\) and \(e(v)=N(y)\),
there is a \(w\in Y\) with \(v=w+\sigma w\).
The converse construction `realNorm_sign` gives
\(e(w+\sigma w)=N(e(w))\).

## Evaluation and conjugation

`realGeometricEquiv` identifies points in split coordinates with the
original torus evaluated on \(\Omega\). Under this identification `realConj`
acts on coefficients by \(\sigma\).
`realEval_conj` follows from the character evaluation formula in
`GroupScheme.EquivariantCharacterValueDescent` and \(\sigma^{-1}=\sigma\).
Evaluation against all characters, using the Galois compatibility of the
lattice pairing, then gives \(g(v(u))=(\sigma v)(\sigma u)\).

## Lifting signs

Suppose \(x=N(y)\) and \(x^2=1\). Every character has value \(1\) or
\(-1\) at \(x\), defining the linear form `realParity` on \(X\) modulo two.
On a fixed character the value is a product \(z\bar z\), which cannot
be \(-1\). Hence the form kills the fixed sublattice.

Apply `Langlands.LinearAlgebra.involutiveLatticeSign` to the involution
\(-\sigma\) on \(X\). Its anti-invariants are the fixed characters just
considered. The resulting integral lift is invariant under \(-\sigma\).
The perfect lattice pairing therefore realizes it by a cocharacter \(m\)
with \(\sigma m=-m\). Evaluating all characters gives \(x=e(m)\).
This is `realNorm_anti_sign`. The argument adapts the mod-two lifting
method of `Langlands.GroupScheme.Torus.RealTorusNormRepresentatives` to
norms by changing the sign of the involution.

If \(e(v)=1\), all pairings with \(v\) are even. Dividing the integral
functional by two and using the perfect pairing proves `realSign_double`.
Finally when \(N(y)=e(v)\) with \(v\) fixed, write \(v-m=2w\) by this
kernel calculation. Conjugating gives \(v+m=2\sigma w\). Adding the two
equalities and cancelling two in the integral pairings proves the lift.
