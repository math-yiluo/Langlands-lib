# Norm-one actions and the Harris discrete-series criterion

The split-centre decomposition writes a real point \(g\) uniquely as
\(s(r)a\), where \(s(r)\) is a positive central scalar and \(a\) lies in
the norm-one group \(G_1\) defined by \(|\nu(a)|=1\).
`extendNormOneAction` assigns to \(g\) the operator \(\chi(s(r))\pi(a)\)
for a norm-one action \(\pi\) and a character \(\chi\) of the real centre.
The product decomposition and commutation of scalar operators give the
monoid homomorphism.

`NormOneActionExtensionStatement` records that extension restricts to
\(\pi\), and that it recovers a full action with central character \(\chi\)
from its restriction. With \(\mathbb Q\)-finite algebra data, continuous
\(\pi\) and \(\chi\) give a continuous extension by continuity of the
two components of the decomposition. A closed complex subspace is
invariant under the extension exactly when it is invariant under \(\pi\),
which gives the equivalence of topological irreducibility. The extension
has the full central character \(\chi\) exactly when \(\pi\) acts by
\(\chi\) on the intersection of the centre with \(G_1\). For a central
element \(z\), the normalized component \(s(r)^{-1}z\) lies in this
intersection, so the two scalar values multiply to \(\chi(z)\).

For the Harris stabilizer \(K_\infty\), `normOneStabilizer` is its
inverse image in \(G_1\). The stabilizer contains the positive central
scalars. Thus the normalized component of every \(k\in K_\infty\)
belongs to the norm-one stabilizer. On a representation with central
character, the orbit of a vector under \(K_\infty\) lies in the span
of its norm-one stabilizer orbit, since the two operators on that
vector differ by a scalar. The reverse containment comes from the
inclusion of the norm-one stabilizer. In
`RealRepresentation.isDiscreteSeries_iff_normOne`, equality of the
orbit spans identifies the two finite-vector submodules, so that the
same square-integrability condition is tested after restriction.

The arguments apply the split-centre decomposition of
`HarrisKottwitzSplitCentre` and the scalar stabilizer inclusion of
`SimilitudeAutomorphicNormOneRestriction` to the Hilbert action and
matrix-coefficient conditions in `HarrisKottwitzRealTests`. The positive
split centre and square-integrability modulo it are used in R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §3, printed pp. 658–659.
