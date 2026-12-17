# Lattice quotients and localized compact supports

`FiniteTypeLatticeStatement` combines the base field and extension
formulas of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.1, pp. 138–140, especially Hypothesis 8.1.9 and Proposition 8.1.13.
It assumes a `CompactExtension` \(E\) over a finite field \(k\) for
a prime \(\ell\) invertible in \(k\), with comparison on separated
schemes and equivariant localization.

Let \(G\) be a commutative group scheme acting on a scheme \(X\), both
locally of finite type over \(k\). Assume the geometric component group
is finitely generated and the geometric stabilizers are quasi-compact.
Let \(L\) be a discrete torsion-free subgroup with represented finite
type quotients \(q:G\to Q\) and \(\pi:X\to Y\) in the sense of
`IsGroupQuotient` and `IsOrbitQuotient`. There is no separatedness
hypothesis on \(Y\). The assertion supplies a \(Q\)-action on \(Y\)
compatible with both projections.

Put \(P=G(\bar k)\), write \(c\) for its component projection and let
\(\sigma\) denote geometric Frobenius. Fix a field isomorphism
\(e:\overline{\mathbf Q}_\ell\to K\). For every \(\sigma\)-invariant
character \(\chi:P\to K^\times\) trivial on \(L(\bar k)\), the
statement supplies a Frobenius-invariant component character \(\xi\)
of \(Q\) inducing \(\chi\) via \(q\) and \(e\). The twist groupoids are
finite in every degree \(n>0\), with
\[
 |(\ker c)^{\sigma^n}|
 \sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|}
 = e\left(\sum_i(-1)^i\operatorname{Tr}(F_i^n)\right).
\]
Here \(p\sigma^n x=x\) and \(F_i\) is the restriction of geometric
Frobenius on \(E.H(Y,i)\) to the translation eigenspace for \(\xi\).

In degree one the class of \(p\) in \(P_\sigma\) is torsion and
defines a weight. For a character of the torsion subgroup of
\(P_\sigma\), each extension to \(P_\sigma\) killing the lattice gives
the trace formula above with the torsion class weight on the left.

The reduction uses the free quotient equivalence on twists, the
identification of neutral fixed groups and `FiniteTypeTraceStatement`
on \(Y\). The degree one clause follows by identifying the weight
using `TwistedClassStatement`. Existence of the compact support
extension is a separate geometric input.
