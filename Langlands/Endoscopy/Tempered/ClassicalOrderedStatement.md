# Classical transfer in ordered packet coordinates

`Langlands.Endoscopy.Tempered.ClassicalOrderedStatement` derives the
ordered test equations for the regular coefficient comparison of
AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.3–D.5, pp. 185–195. It expresses the comparison using
compact-normalized centralizers in the orbital rows. The slice
equations can use different normalizations of the centralizer
measures.

## Normalization

Use a \(p\)-adic field \(F\), a unitary additive character \(\psi\)
and a self-dual Haar measure \(\tau\). For Lie kernels \(P,Q\) on
\(G,H\) assume the linear isometries to a `ClassicalTriple` and its
three `TorusAction` conditions as in `ClassicalRayComparisonStatement`.
Write \(\varepsilon\) for the quotient of the source `spectralTate`
by the product of the two target values at \(\psi,\tau\).
There are `WeilData` for the given pairings satisfying `Kottwitz`
with \(\Delta_w=\varepsilon\) and \(\Delta_s=\Delta_{\rm opp}=1\).
The torus epsilon functions at \(\psi\) have the indicated spectral
values, the common epsilon function equals the target function, and
the two root forms equal their corresponding \(q,q'\), with
`OppositeIsotropic` on the second. In particular
\((P.\mathrm{gamma}/Q.\mathrm{gamma})\varepsilon=1\).

Use a normed ultrametric algebraic closure \(K\) with continuous
structure map. Fix an ordinary context with \(G\) also on the
quasi-split side, carrying roots, with auxiliary group factors on
every diagram. Assume ordinary geometry for Lie data \(D\), kernel
compatibility, compact normalization, the ordinary kernel comparisons
for \(D\) and the identity of \(H\), and `OrbitalBoundStatement`.
The group factor must be Whittaker normalized with \(\varepsilon\)
and satisfy `GroupFactors.Absolute` on rational points.

There are homogeneous Lie data \(E\) with the same rows and image
as \(D\), and one nonzero constant multiplying its transfer factor.
They retain ordinary geometry and kernel comparison and have finite
orbits as in `OrdinaryFinite`, with cutoffs. Near zero, on matching
Lie pairs, the group factor on any corresponding exponentials times
the target discriminant factor equals the new Lie factor times the
source discriminant factor.

## Ordered rows

Split \(H\) as the product of connected reductive \(L,R\) via the
given morphisms and their joint linear differential \(e\). Assume
compact-normalized factor kernels \(A,J\), product group Haar
measure and the isometry to the product pairing \(\beta\). The Lie
measure of \(Q\) maps to the product measure. The ratio of Weil
indices is `fourierTransferFactor` for the pairing of \(P\) and
\(\beta\). There are convergence witnesses for both factors and
regularity witnesses for all three families of orbit representatives.

Use the componentwise action, right invariance on the factors and
local exponential charts of `OrderedCriterionStatement`. Identify
rational points with the connected groups via the specified
topological group isomorphisms. Require the normalized transfer data
with `OrderedRow` for every label, the three `ComponentRows`
comparisons and the ordered matching equivalence for tests supported
on the indicated components. Require the source Haar measure, action
and chart to transport along its isomorphism.

Fix a `FactorIndex` with target \(y\), source representatives
\(x_j\), and a diagram at \((y,x)\) whose source coordinate is
\(x\). Assume the rescaled pinning, principal expansion and rational
Kostant lift modulo the center as in `KostantCoverIncidentStatement`.
Then the first factor of the diagram is one and there is a rational
lift \(Y_0\) of the opposite principal vector.

For three character germs require their dimensions to be the orbit
dimensions of \(x,(ey)_1,(ey)_2\) respectively. Choose a field unit
\(t\) with \(t^{2n}\to0\) and dilation radius of norm less than one.
Assume the following slice data.

* The source representative \(N(a_0)\) is rationally conjugate to
  the image of \(Y_0\). Only \(x_{J_0(a_0)}\) can have scaled
  conjugates accumulating there.
* For nonzero complex \(m_j\) and Lie discriminant factors \(d_j\),
  every choice of weights \(d_jm_jv_j\) on the source row gives
  `RegularSlices` with coefficients \(v_{J_0(a)}\).
* The two factor rows have `RegularSlices` with constant coefficients
  \(1/b_1,1/b_2\), where \(m_{J_0(a_0)}=b_1b_2\).

Take symmetry and nonsingularity witnesses for \(\beta\) and an
additive Haar measure equal to the product of the factor measures.
Put
\[
 \Lambda(a)=E.\Delta(y,x_{J_0(a)})\,m_{J_0(a_0)}/m_{J_0(a)}.
\]
Then \(x_{J_0(a_0)}\) is rationally conjugate to \(x\), and
\(\Lambda(a_0)=E.\Delta(y,x)=\varepsilon\). Multiplying this value
by the Fourier transfer factor gives one. The product-coordinate
`WeilData` satisfy `Kottwitz` and have normalized nilpotent factor
\(\Lambda(a_0)\), with the same root forms and epsilon functions as
before. `TensorTests` holds for the transported charts and ordered
matching, the given additive measures and pairings, and coefficient
function \(\Lambda\). In particular the two target slice coefficients
in these tests are both one.
