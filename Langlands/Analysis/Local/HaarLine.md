# The Haar line and its dual

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.2.4 pp. 34–35, put the transfer map on invariant tests tensored with the complex line carried by a Haar measure. In I.3.1 pp. 56–57 the target of the constant term carries the line for the Levi. See also V.1.2 p. 469 for the real map $\phi_{\widetilde M}$ and V.1.3 pp. 474–475 for the dual line on orbital distributions. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Coordinates without a base measure

`Langlands.HaarLine` gives a model for this convention, derived from Haar uniqueness. Work with a locally compact topological group $G$ and its Borel sets. A `Normalization G` is a positive left Haar measure in Mathlib's sense, finite on compact sets and positive on nonempty open sets. Write $r(\nu,\mu)$ for `ratio ν μ`, the complex image of the nonnegative real `Measure.haarScalarFactor ν μ`. Its direction is the factor multiplying the $\mu$ integral to give the $\nu$ integral on continuous compactly supported real tests. In the regular case $\nu=r(\nu,\mu)\mu$ as measures, using the underlying real factor. The definition via tests works even without assuming regularity or second countability.

`Mes G` is the complex subspace of families $x$ on all normalizations satisfying
$$
x_\mu=x_\nu r(\nu,\mu).
$$
Thus the family $[\nu]_\mu=r(\nu,\mu)$ belongs to this space by `haarScalarFactor_eq_mul`. This is `vector ν`. Evaluation at $\mu$ gives `coord μ`, with inverse $z\mapsto z[\mu]$ by the defining relation and $r(\mu,\mu)=1$. The dual `DualMes G` has coordinate `dualCoord μ` given by evaluation at $[\mu]$, with inverse sending $1$ to `covector μ`, the functional $x\mapsto x_\mu$.

## Pairing

For a complex test space $V$ and a space $D$ acting through $L:D\to V^*$, `testCoord μ V` and `distCoord μ D` contract the last factor in $V\otimes\mathrm{Mes}(G)$ and $D\otimes\mathrm{Mes}(G)^*$ with the respective coordinates. Both are linear equivalences by the right unit isomorphism for tensor products. `pairing μ L` applies $L$ in these coordinates. One may take the full algebraic dual, a subspace of it, or a space with a forgetful map to the algebraic dual. In particular this construction does not identify all algebraic functionals with continuous or orbital distributions. It covers the algebraic pairing for the same group on both sides. Transfer and weighted induction between different groups require additional maps.

`CoordinatesStatement` asks for dimension one on both sides, the nonzero vector and normalized evaluation identities, the basis and coordinate changes, and cancellation in the pairing. Under $\mu\mapsto\nu$ with $a=r(\nu,\mu)$, the test coordinate changes by $a^{-1}$ and the distribution coordinate by $a$. The pairing is therefore independent of the choice on all tensors. On pure tensors the requested value is
$$
\langle d\otimes\varphi, f\otimes x\rangle=\varphi(x)L(d)(f).
$$
All duals and tensor products here are complex linear, with no conjugation.
