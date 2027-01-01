# Ordinary terms of a principal model

`ArithmeticBranchTransport` expresses the ordinary term of the stable
recursion as a finite sum of transfer factors times weighted orbital
integrals. `PrincipalModel.OrdinaryTransport` compares all the bounded
classes of two models before restricting to the summation sets. For a
bijection $e$ of these classes and a factor $r_k\in\mathbb C^\times$, the
normalization is

$$
\Delta_P(k)=r_k\Delta_Q(e(k)),\qquad J_Q(e(k))=r_k J_P(k).
$$

The first equality gives equivalence of membership in the finite supports,
including when they are both empty. The resulting `classes` equivalence and
the independent semisimple comparison of `PrincipalCosetTransport` give
`OrdinaryTransport.change`, with all the data needed for `PrincipalModel.Change`.

`of_tests` derives the first equality from measured transfer on two added
finite Hecke spaces. The hypotheses include the weighted identity above.
On a spanning family of source tests $f$, there must be a target test $g$
with equal stable orbital value and ordinary orbital values satisfying
$O_Q(e(k),g)=r_k O_P(k,f)$. No linear choice of $g$ is required.

The transfer law for each `MeasuredTransfer` extends from its defining
family to all tests by linearity. Multiply the target transfer vector by
$r_{e^{-1}(j)}$ at index $j$ and reindex by $e^{-1}$. Its ordinary orbital
sum now agrees with the source transfer sum on the stated spanning family,
hence everywhere. The source orbitals are linearly independent by
`Enlargement.Measures.independent` applied to the raw families, source case
membership and conjugacy measure hypothesis. Injectivity of their linear
combination map identifies the two vectors and gives the transfer factor
equality at every class.
