# Real descent of actions on a zero Levi Cartan

`IsRealizedZeroLeviCartanAction` asks whether a linear endomorphism of a
Cartan subalgebra is induced by conjugation by an element of the full real
zero Levi. Suppose a complex Levi element \(n\) induces this endomorphism.
In monomial coordinates for the complex Cartan centralizer, let \(S\) be
the involution on the cocharacter lattice and suppose the cocycle
\(n^{-1}\overline n\) is the anti-invariant cocharacter \(a\) evaluated at
\(-1\). The theorem
`isRealizedZeroLeviCartanAction_iff_mem_torusDifferenceLattice` says that
the endomorphism is realized precisely when \(a\in(1-S)X_*(T)\).

The logarithmic period argument of `ReflectionLatticeObstruction` shows
that a torus coboundary of this form has \(a\in(1-S)X_*(T)\).
Conversely, an expression \(a=(1-S)k\) gives the coboundary of the
monomial with exponent \(-k\) at \(-1\). A real representative makes
the cocycle a coboundary by comparing it with \(n\) inside the Cartan
centralizer. In the converse direction, adjusting \(n\) on the right
by the inverse of the torus element preserves its Cartan action and
makes it conjugation-fixed. Real-point descent gives an element of the
full real Levi. Its split part centralizes the Cartan, so its zero Levi
part realizes the same endomorphism.

The criterion applies to products of Cartan reflections once their
complex representatives and cocycle vectors are specified. It is
the representative calculation behind the real Weyl quotient in
Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups* (1983), §3.7, equations (3.7.4)–(3.7.5).
