# Ordered transfer tests from a rational pinning

`Langlands.Endoscopy.Tempered.PinnedOrderedStatement` gives a
conditional construction of orbital tests for the regular coefficient
comparison in [AGIKMS, Appendix D.3–D.5, pp. 185–195](https://arxiv.org/abs/2410.13504v3).
The construction uses the opposite simple root vectors for the chosen
pinning and allows compact normalization of the stabilizer measures.

## Pairings and ordinary data

Fix a \(p\)-adic field \(F\), its topological data, a unitary additive
character \(\psi\) and self-dual Haar measure \(\tau\). Assume the
`ClassicalTriple`, the two linear identifications of the kernel
pairings of \(P,Q\) with the source form and the sum of the two
target forms, and the three `TorusAction` hypotheses of
`ClassicalOrderedStatement`. Put
\[
 \varepsilon=\frac{\operatorname{spectralTate}(\psi,\tau,C_0.a,\sigma)}
 {\operatorname{spectralTate}(\psi,\tau,C_1.a,\sigma_1)
  \operatorname{spectralTate}(\psi,\tau,C_2.a,\sigma_2)} .
\]
There are `WeilData` satisfying `Kottwitz`, with \(\Delta_w=\varepsilon\),
\(\Delta_s=\Delta_{\mathrm{opp}}=1\). The torus epsilon functions at
\(\psi\) equal the numerator and denominator respectively, the common
function equals the target function, and the two root forms equal
their corresponding \(q,q'\) with `OppositeIsotropic` on the second.
The ratio of the kernel Weil indices times \(\varepsilon\) is one.

Use a normed ultrametric algebraic closure \(K\) with continuous
structure map. Take an ordinary context \(C\) for \(G,G,H\) with
`HasPinnedDualGroups` and pointwise identity twist. Assume auxiliary
group factors on every diagram, ordinary geometry for \(D\), kernel
compatibility, compact normalization, ordinary kernel comparisons for
\(D\) and for the identity on \(H\), and a Whittaker-normalized group
factor with the above \(\varepsilon\) satisfying `GroupFactors.Absolute`.
There are homogeneous ordinary data \(E\) with the same rows and
image, whose factor is a single nonzero multiple of the factor of
\(D\). They retain geometry and kernel comparison and satisfy
`OrdinaryFinite` and the cutoff property. Near zero on related
pairs, the group factor on the exponentials times the target square
root discriminant equals the new Lie factor times the source square
root discriminant.

## Row and lowering vector

Let the two projections exhibit \(H\) as a product of connected
reductive groups \(L,R\) on points over every test scheme. Take
their joint differential \(e\), compact-normalized kernels \(A,J\),
product group Haar measure and the orthogonal sum identity for the
pairing \(\beta\) of the factors. The additive measure of \(Q\)
maps to the product measure. The ratio of Weil indices equals the
Fourier transfer factor for \(P\) and \(\beta\). There are convergence
witnesses on the two factors and regularity witnesses for the three
families of rows. Some `FactorIndex` has nonempty source transversal
and a target point in the Lie algebra of the pinned torus of \(H\).

Use the componentwise action, right invariant factor Haar measures
and local exponential charts as in `ClassicalOrderedStatement`.
Identify the three groups of rational points with the connected
groups in the ordered packet data. Assume the three normalizations
of transfer data, `OrderedRow` for each label, the three `ComponentRows`
conditions and the matching equivalence on tests supported on the
specified components. Transport the source Haar measure, action and
chart along its topological group isomorphism.

For every `FactorIndex` with target point \(y\) there is a diagram at
\((y,x)\) having quasi-split coordinate \(x\), trivial lift and a
factor choice with first factor one. There is also a rational
vector \(Y_0\) on the simply connected cover. Opposite simple root
vectors with bracket against the pinned vectors equal to the
corresponding coroot tangents exist, and every such family sums to
the scalar extension of \(Y_0\). Write \(\pi\) for the differential
of the map from the cover to \(G\).

## Coefficient and tests

Take three character germs of dimensions the orbit dimensions of
\(x,(ey)_1,(ey)_2\), a source label \(a_0\), and \(t\in F^\times\)
with \(t^{2n}\to0\) and dilation radius of norm less than one.
Assume `KernelRows.MassSlices` on all three rows for these germs and
this \(t\). Write \(x_j\) for the source representatives, \(m_j\)
for their masses and \(J_0\) for their index map. Assume that if
\(\pi Y_0\) lies in the closure of the scaled conjugates
\(t^{2n}\operatorname{Ad}(g^{-1})x_j\), then \(j=J_0(a_0)\).
Define
\[
 \Lambda(a)=\frac{E.\Delta(y,x_{J_0(a)})}{m_{J_0(a)}}\,m_{J_0(a_0)}.
\]
Then \(x_{J_0(a_0)}\) is rationally conjugate to \(x\), and
\(\Lambda(a_0)=E.\Delta(y,x)=\varepsilon\). The Fourier transfer
factor times this value is one. Product-coordinate `WeilData` satisfy
`Kottwitz` with normalized nilpotent factor at one equal to this
value. Their two root forms agree heterogeneously with the original
ones, and the three epsilon functions agree.

Finally `TensorTests` holds for the transported source chart, the
factor charts and `chartMatches`, using \(P.dx\) and \(A.dx\otimes
J.dx\). It gives tensor rows, coset volumes and Fourier integrals,
dimension identities, matching neighborhoods, simultaneous scaling
and regular slice coefficients \(\Lambda,1,1\). The incidence and
weighted slice calculations are hypotheses of this result.
