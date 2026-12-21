# Refinement by a subgroup of full rank

Ngô, *Le lemme fondamental pour les algèbres de Lie*, pp. 138–139,
discusses finite-index refinements after Hypothesis 8.1.9. Proposition
8.1.13 on p. 140 compares character spaces for a Frobenius-stable
subgroup of maximal rank. `FullRankRefinementStatement` states the
geometric construction needed to apply this comparison starting with
a subgroup of geometric points.

Let a commutative group scheme \(G\) act on \(X\), both locally of
finite type over a finite field \(k\). Suppose \(\pi_0(G_{\bar k})\)
is finitely generated and the geometric stabilizers are quasi-compact.
Let \(L\) be a discrete torsion-free subgroup scheme of \(G\) with
represented fppf quotients \(q:G\to Q=G/L\) and \(\pi:X\to Y=X/L\)
of finite type. Write \(\sigma\) for geometric Frobenius.

Take any subgroup \(A\le L(\bar k)\) with \(\sigma A=A\) such that
for every \(g\in L(\bar k)\) some positive power \(g^n\) lies in
\(A\). The power condition says that \(L(\bar k)/A\) is torsion.
For a finitely generated free abelian group this is equivalent to
equality of ranks.

The conclusion gives a discrete subgroup scheme \(L'\) with
\(L'(\bar k)=A\) of finite index in \(L(\bar k)\), represented finite
type quotients \(q':G\to Q'=G/L'\), \(\pi':X\to Y'=X/L'\), and
finite étale surjections \(f:Q'\to Q\), \(r:Y'\to Y\) satisfying
\[
  f q'=q,\qquad r\pi'=\pi .
\]
If \(Y\) is separated, so is \(Y'\). The action descends to a
\(Q'\)-action on \(Y'\) making \(r\) equivariant over \(f\) for
every compatible descended action on \(Y\). The condition
[`IsKernelTorsor`](LatticeTransition.md) includes the étaleness and
surjectivity of \(r\). On each test scheme two sections of \(Y'\)
with the same image differ by a unique section of \(\ker f\).

The link with full rank comes from [`LatticeGroup`](LatticeGroup.md)
and [`ComponentLattice`](../../GroupTheory/ComponentLattice.md).
The image of \(L(\bar k)\) in the component group has finite index,
and the projection is injective there because geometric points of
the neutral group are torsion. Thus \(L(\bar k)\) is finitely
generated and the power condition gives finite index. The subgroup
\(A\) is itself a component lattice. The relevant geometric steps
are [`DiscreteLattice`](DiscreteLattice.md) for realization,
[`LatticeGroupExistence`](LatticeGroupExistence.md) and
[`LatticeRefinement`](LatticeRefinement.md) for representability,
and [`LatticeAction`](LatticeAction.md) and
[`LatticeTransition`](LatticeTransition.md) for the actions.

In particular a character on the geometric points of \(Q\) and its
pullback along \(f\) agree after pullback to \(G\). This is the
character condition in [`LatticeTransfer`](LatticeTransfer.md)
for separated quotients and in
[`FiniteTypeTransfer`](FiniteTypeTransfer.md) for a compact support
extension equipped with the specified finite étale pullbacks.
