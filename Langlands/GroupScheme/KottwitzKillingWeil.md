# Killing forms for a Weil-restricted division factor

`Langlands.GroupScheme.kottwitzKillingWeil` proves
`KottwitzKillingWeilStatement`. Let $D$ be a central division algebra of
degree $n$ over a finite extension $E/k$ in characteristic zero. Put
$B=M_n(E)$ and write $P,Q$ for the Weil restrictions of the norm-one groups
of $D,B$ respectively. We compare maps $i:Q\to G$ and $j:P\to H$ into
ambient groups, assuming $di$ injective.

Over an algebraically closed field $\Omega$ extending $k$,
`relativeNormComparison` gives a splitting
$e:\Omega\otimes_k D\simeq\Omega\otimes_k B$ preserving the given copies of
$E$. By `weilNormOneComparison` it yields a geometric comparison $\varphi$
from $P$ to $Q$ with inner Galois discrepancies. The proof uses the action
of this particular comparison on dual numbers.

For any local group isomorphism over $\Omega$, `differential` constructs a
Lie algebra isomorphism on the extended tangent spaces. It transports the
Lie map of `LocalGroupIso.toBaseChangeIso` along the base change and scalar
extension equivalences. Its effect on dual-number points follows from
`LocalGroupIso.toBaseChangeIso_hom_points` and naturality under the
identification of the test spectra. Thus a matching ambient comparison
from $H$ to $G$ gives a Lie isomorphism $F$ satisfying
\[
  (di)_\Omega\circ d\varphi = F\circ (dj)_\Omega.
\]
Here `scalar_target` checks the scalar extension of a differential on pure
tensors, and `match_diff` verifies this square on points.

In the trace-zero coordinates $a,b$ for $P,Q$ from `weilNormOneLie`, a
tangent vector $x$ of $P$ gives the dual-number tensor
$1+\varepsilon\otimes a(x)$. Comparison on points takes this to
$1+\varepsilon e(1\otimes a(x))$, with coefficients extended to dual
numbers. Projecting the first tensor factor onto the coefficient of
$\varepsilon$ gives
\[
  b_\Omega(d\varphi(1\otimes x))= e(1\otimes a(x))
\]
inside $\Omega\otimes_k B$. The projection identity `eps_injective` is
proved by tensor induction.

Finally identify $B$ with endomorphisms of $E^n$. Ordinary trace agrees
with reduced trace by `reducedDegree_mul_eq_mul_reducedTrace` applied to
the cyclic ordinary trace, since its value on the identity is $n$ and
$n$ is nonzero in $E$. The bracket formula for $b$ and the Lie homomorphism
property of $di$ give the commutator identity on the split side. For $n>1$,
`transfer` uses the two commuting squares above to supply the scalar-extended
witness in `kottwitzKillingDivision`, then changes coordinates back to the
original tangent spaces. This yields the trace decomposition of index $n-1$.
For $n=1$, both algebras have dimension one and reduced trace sends the
identity to one. Both kernels vanish, so `TraceDecomposition.same` and
a change of coordinates give index zero.
