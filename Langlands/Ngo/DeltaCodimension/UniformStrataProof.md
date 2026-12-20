# Uniform root valuation strata for bounded defect

`Langlands.Ngo.DeltaCodimension.uniformStrata` proves
[`UniformStrataStatement`](UniformStrata.md). One primitive root and one
jet level suffice for all defects up to the given bound $B$.

## One rotation and one level

Write $W$ for the Weyl group. In good characteristic,
[`weylOrderUnit`](../GoodCharacteristicProof.md) makes $|W|$ a unit in $k$.
Since $k$ is algebraically closed, choose a primitive $|W|$th root $\xi$.
For $w\in W$ of order $\ell$, the divisibility $\ell\mid |W|$ makes
$\xi^{|W|/\ell}$ primitive of order $\ell$. These are exactly the
rotations `rootRotation` used by the labels.

The Cartan basis dual to the scalar extension of an integral basis of
$X$ identifies the Cartan dimension with $n=\operatorname{rank}_{\mathbb Z} X$.
Apply [`boundedLabels_spec`](../../Algebra/RootValuation/BoundedLabels.md)
to `Local.lieAction k P` with bound $B$. Every label in the union for
$\delta\le B$ satisfies the numerical condition for `boundedLabels`,
so the union is finite. For each such label write $c$ for the conductor.
The lemma `index_of_label` computes
$$
e=\frac{\sum_i m_i+\ell c}{2\ell}
 =\frac{\ell(2\delta+c)+\ell c}{2\ell}=\delta+c
$$
by exact division since $\ell>0$. Thus the level bound in `boundedLabels_spec`
gives $2e<N$ for $N=2(B+n)+1$.

## Realization and codimension

At this level [`rootCodimension`](RootCodimensionProof.md) supplies the realization and
equates the scheme codimension with the linear cost through degree
$\ell N-1$ plus $e$. Nonemptiness of the root stratum supplies an arc
in the twisted Cartan stratum by the definition of `rootStratum`.
For $\delta>0$, the last clause of `boundedLabels_spec` applied to that
stratum bounds the linear cost plus $\delta+c$ below by $\delta+1$.
Substitute the index equality and cast this inequality to `ENat`.

## Geometric membership

For any algebraically closed extension and any compatible generators $G$,
[`geometricJets`](GeometricJetsProof.md) at the same $N$ identifies arc membership in
the extended stratum with membership of the jet point in the base locus.
First rewrite `HasSplitDefect` using
[`defectLabels_iff`](DefectLabelsProof.md). In the
forward direction, the resulting witnesses already supply $G$ and a
label, so apply the jet criterion to those witnesses. In the reverse
direction, choose $G$ using
[`generatorExtension`](GeneratorExtensionProof.md), then use the
criterion backwards for the given label. This produces the required
arc membership with those generators.
