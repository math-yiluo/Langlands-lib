# Measure in the two additive blocks of a radical

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.2, use the splitting and the self-dual measure
on the base field to normalize unipotent measures. The quotient integral
in §1.7 enters Theorem 6.5.1, Step 3, pp. 115–116. The derived statement
`MainDiagram.RadicalMeasureStatement` gives a test for the normalization
and transports it to both integrals in that comparison.

Take a second countable locally compact topological abelian group $K$
with a Borel additive Haar measure $\mu$. The intended $K$ is the base
field with the measure underlying the self-dual measure used in the
normalizing factors. A `RadicalChart` is a homeomorphism $c$ from
$K^d\times K^e$ onto the maximal radical $N$ of a reflection, with
$$
 c(a,b)c(x,y)=c(a+x,b+q(a,x)+y).
$$
This law allows a central correction such as the cross term in a
three-block upper unitriangular matrix. Either block may be empty.
The measure `volume` is the image by $c$ of the product `entries` of
$d+e$ copies of $\mu$.

The statement gives left Haar and right invariance of this measure.
For any $S\subseteq K$ with finite positive mass, another Haar measure
$\nu$ on $N$ agrees with it if and only if
$$
 \nu(c(S^d\times S^e))=\mu(S)^{d+e}.
$$
Changing the chart by $(x,y)\mapsto(x,t(x)+y)$ preserves the measure.
For the two quotient measures pushed from this same `volume`, the two
`Realizes` conditions are respectively equivalent to weak integral tests
at the identity with $f(w^{-1}c(x,y))$ and `entries`. The test applies
to each induced module with its own representation and intertwiner.

Identifying the chart with coordinates normalized by the chosen root
vectors, or verifying the box mass for a prescribed Haar measure, is a
separate geometric input. The group law alone does not determine the
scale of the coordinate axes. In particular the statement makes no
identification between field measures in different bases of an extension.
