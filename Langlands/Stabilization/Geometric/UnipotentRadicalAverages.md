# The radical measure of a unipotent constant term

`UnipotentRadicalAveragesStatement` is a sufficient condition for the
`LeviInduction.RadicalMeasure` used in ordinary rational unipotent induction.
It combines the geometry of the radical translate with the analytic averaging
in Arthur, *A stable trace formula I*, §1 (1.7) and §2 pp. 30–34.

Fix a lift in the Levi with semisimple part one. Write $L$ and $G$ for the
source and target height domains of the corresponding components. Assume
finite local unipotent representatives, the boundedness assertion for
unipotents, a finite indexing of the rational target classes and measured
orbital ratios on that indexing. The image of the chosen source quotient
measure under its orbit map is assumed finite on compact sets.

Suppose $G$ has the closed semidirect product $P=M U$, continuous Levi
projection, compact factorization $G=P K$, unimodularity and Haar measures
of `ParabolicOrbitalMeasureStatement`. Assume also its closed embedding
$j:L\to M$ and agreement of conjugation actions. Require that the chosen
point maps to the rational point under the given Levi embedding. For a
rational parabolic with this Levi, identify the product of the points of its
geometric unipotent radical at the chosen places with $U$ by a topological
group isomorphism agreeing with the coefficient maps into $G$.

For each pair of tests $f,g$ in the constant-term relation require only on
the chosen $L$-class that

$$
  g(c)=\int_U\int_K f(k^{-1}j(c)u k)\,dk\,du.
$$

Here both tests are evaluated in the indicated components. This hypothesis
fixes the normalization of the constant term on that class.

The conclusion is that the average of the embedded orbital measure under
$(m,u,k)\mapsto k^{-1}muk$ is the underlying measure of a radical measure.
In particular it is σ-finite and conjugation invariant, almost every point
has a height-domain class meeting a radical translate on an open set, and
it represents the source orbital integral of $g$ on $f$. Every target test
is integrable on this component against the average. The assertion leaves
the construction of the parabolic coordinates and the verification of the
pointwise constant-term formula as separate inputs.
