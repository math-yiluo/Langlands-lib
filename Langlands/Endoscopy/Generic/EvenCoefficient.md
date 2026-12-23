# The regular coefficient for the rational even special orthogonal group

`EvenCoefficientStatement` gives the character expansion at the pinned
regular orbit for the generic packet argument of AGIKMS, Appendices
D.1 and D.3. It uses the measure conventions of `ClassicalPatch` and
the expansion predicate `WhittakerExpansion` from `UnitaryCoefficient`.

Let \(F\) be the carrier of a `PadicField` with the indicated topological
data. Use the determinant-one isometries of
\(H^m\perp\langle 2,-2d\rangle\), with Lie algebra \(Y\). Assume the
stated topological and Borel structures, a group Haar measure \(\mu\),
an additive Haar measure \(dY\), and a matrix exponential chart \(e\)
taking zero to the identity. A positive rescaling of \(\mu\) is right
invariant and agrees with \(dY\) on all sufficiently small compact open
sets through every conjugate of \(e\). The same rescaling works for all
unitary additive characters \(\psi\) and trace scales \(c\in F^\times\).

For each such choice take \(x=S/2\) for the rational shift of `EvenShift`.
There is a compact open additive subgroup \(L\) of \(Y\) such that for
every injective continuous linear frame \(C:F^J\to Y\) of the Lie
centralizer of \(x\), with \(J\) finite and \(db\) an additive Haar
measure on \(F^J\),
\[
 q=\frac{dY(L)}{db(C^{-1}L)}\ne 0.
\]
There is an orbit term at \(x\) with any prescribed complex weight and
`FrameMass` \(q\) relative to \(e,C,db\). Its integral is the distinguished
regular distribution of `WhittakerExpansion` in dimension \(2m(m+1)\),
for the pairing \(c\,\mathrm{lieTrace}\), the nilpotent cone in \(Y\) and
the datum `evenUnipotent`, `evenWhittaker` with parameters \(\psi,c\).

This supplies the Whittaker lattices and, for each character family,
a germ expansion with the specified orbit, homogeneity and invariance
properties. Under individual Whittaker multiplicity one for the family,
the distinguished coefficient is one precisely for the members with a
nonzero Whittaker functional and zero for the others. No uniqueness of
a generic packet member is assumed in this coefficient calculation.
