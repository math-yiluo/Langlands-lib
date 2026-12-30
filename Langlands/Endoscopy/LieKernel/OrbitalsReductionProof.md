# A single-test criterion for regular orbital integrals

`OrbitalsProof.orbitalsReduction` proves
[`OrbitalsReductionStatement`](OrbitalsReduction.md). The five properties
of regular orbital integrals hold if and only if the one-test estimate
[`OrbitalOriginBoundStatement`](OrbitalOriginBound.md) holds in the same
universe.

Let \(F\) be a nonarchimedean local field of characteristic zero and \(G\) an
affine connected reductive group scheme locally of finite type over \(F\).
Fix a kernel `P` for a unitary additive character of \(F\), with coherent
centralizer measures. For a Schwartz–Bruhat test \(f\) on the Lie algebra,
write \(J(X,f)\) for `P.J x f`. At a regular semisimple point \(X\) it is
\[
 |D(X)|_F^{1/2}\int_{G_X(F)\backslash G(F)}
          f(\operatorname{Ad}(a^{-1})X)\,d\nu_X(a).
\]
Here \(D(X)\) is the determinant of \(\operatorname{ad}(X)\) modulo its
kernel, and \(\nu_X\) is the quotient measure supplied by `P.measures`.
Elsewhere \(J(X,f)=0\).

## The two directions

Suppose first that all five properties hold. Choose a compact open additive
subgroup \(V\) of the Lie algebra by
`compactOpenExhaustion_of_finiteDimensional`. It is closed by Hausdorffness.
Apply the global bound to \(\mathbf 1_V\). For every regular centralizer the
same bound works on the entire Lie algebra as a neighbourhood of zero.

Conversely, given the one-test estimate, apply
[`OrbitalDilation.orbitalDilation`](OrbitalDilationProof.md) to get the
bound for all tests at each fixed centralizer. The following steps turn
that bound into the five properties. The local constancy argument is
independent of the bound.

## Local constancy in the Lie algebra

`Kernel.J_eventually_of_regular` gives an ambient neighbourhood of each
regular semisimple \(X\) on which \(J(\cdot,f)\) is constant. It applies
[`Kernel.J_eventually`](OrbitalVariation.md) with the compactness lemma
from [`CartanCompact.cartanCompactness`](CartanCompactnessProof.md).
Three geometric facts enter.

* [`RegularCartan.torus_eq_of_regular`](RegularCartanConull.md) identifies
  the stabilizer of every regular semisimple element of
  \(\mathfrak t_X=\ker\operatorname{ad}(X)\) with \(G_X(F)\).
* [`RegularLocal.eventually_regular`](RegularLocal.md) supplies a neighbourhood
  of \(X\) of regular semisimple points with constant discriminant factor.
* For every neighbourhood \(U\) of \(X\), `RegularLocal.eventually_conj_cartan`
  expresses all sufficiently close points as \(g\cdot v\) with
  \(v\in U\cap\mathfrak t_X\) and \(g\in G(F)\).

The first two facts and compactness give constancy along the Cartan.
Indeed the conjugators meeting the support of the test can be taken in
a common compact set modulo \(G_X(F)\). Local constancy of the test then
gives identical orbit functions near \(X\) on this Cartan, and coherence
identifies the quotient measures. Taking \(U\) from this conclusion in
the third fact extends constancy by conjugation invariance.

## Assembly

`OrbitalsProof.orbitals_of_orbitalBound` derives
[`OrbitalsStatement`](Orbitals.md) from the
[bound for a fixed centralizer torus](OrbitalBound.md).
[`Kernel.converges` and `Kernel.J_smul`](OrbitalConvergence.md) give
absolute convergence and invariance. The former uses the closed orbit
embedding to pull compact support back to the quotient. The latter
transports the compatible quotient measure by conjugation and also
covers the zero extension. Local constancy is the preceding result.

For compact support, `Kernel.J_cartan_hasCompactSupport` uses the
properness clause of `CartanCompact.cartanCompactness`. All points of
\(\mathfrak t_X\) whose orbit meets the support of \(f\) lie in a compact
subset of the **whole Cartan**. Outside it the orbit function vanishes,
so it contains the support of \(J(\cdot,f)\) restricted to this Cartan.

Finally, [`cartans`](CartansProof.md) gives finitely many representatives
for the rational conjugacy classes of regular centralizer tori. For each
representative take a positive bound from `OrbitalBoundStatement`.
`Kernel.J_bounded` conjugates the argument into a position with one of
these stabilizers and uses invariance. One plus the sum of the finitely
many bounds works for all regular semisimple arguments of the given test.
