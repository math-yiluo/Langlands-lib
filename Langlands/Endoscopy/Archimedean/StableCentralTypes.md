# Uniform projections of auxiliary stable classes

`CompactTransfer.StableCentralTypesStatement` is a derived form of the
compact type argument for auxiliary stable classes in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.2.1,
IV.2.9 and IV.3.4, pp. 441–443, 456–457 and 461–462.

Use a topological twisted space with a chosen base point over a linear
real reductive group \(G\). Fix a closed central subgroup \(C\), a
continuous character \(\chi\) of \(C\), Haar measures on both groups
with the subgroup measure right invariant, and a compatible measure on
\(C\backslash G\). Write \(A\) for the smooth compactly supported tests
and \(D\) for the smooth inverse-character tests with compact support
modulo \(C\).

For an \(\omega\)-representation acting by \(\chi\) on \(C\), a linear
twisted trace defined on all of \(A\) gives a unique linear trace on
\(D\) satisfying the quotient integration condition of `CentralTrace`.

## Spectral assumptions

Use a `TraceModel` for \(A\) with ordinary spectral labels \(J\), including
its Weyl image and interpolation hypotheses. Let \(N\) be a subspace of
\(D\) and take a system of linear coordinates \(S\) on \(D/N\). In the
stable application \(N\) is the common kernel of the stable orbital
integrals. Assume a finite-fibre map \(q\) from coordinate labels to
\(J\). For each coordinate \(y\) assume that its pullback to \(D\) is a
finite linear combination of quotient traces as above, each having
ordinary trace in `eigenSpan` for \(q(\operatorname{label}(y))\). This
is a condition on the actual trace functions and ordinary elliptic
evaluations. The statement leaves the identification of these spectral
data for a given group as a hypothesis.

## Conclusions

* A finite bound on both compact type sets of a representative gives a
  uniform finite bound on the labels supporting its coordinates.
* For any fixed finite set of coordinate labels there is a uniform
  finite compact type bound for realizing every coordinate family in
  the image supported there.
* For each finite \(s\subset J\), one finite compact type bound suffices
  to realize the projection of **every** class onto the coordinates
  with \(q(\operatorname{label}(y))\in s\), setting all other coordinates
  to zero. The input class can have unrestricted spectral support.

Realization means equality of the indicated coordinates. When the
coordinates separate classes this also determines a unique quotient
class. The construction uses ordinary spectral cuts followed by central
averaging, so no choice of a preferred representative in the quotient
is required.
