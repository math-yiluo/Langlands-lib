# Isolation of a principal nilpotent orbital distribution

`Langlands.Endoscopy.SplitBC.SplitOrbitIsolationStatement` concerns the
split symplectic and split odd special orthogonal groups in the matrix
models of Appendix A.3, over a field `K : PadicField.{0} p` with supplied
`TopologicalData`. Let $G$ be the group of points, $X$ its Lie algebra,
$Y=\sum_i c_i\,\mathrm{negativeSimple}_i$ with each $c_i\ne 0$, and
$H=G_Y$. The lemma `continuousAdjointAction` supplies continuity of the
action by matrix conjugation using continuity of multiplication, inversion
and the matrix projection. Use the module topology on $X$, Borel
structures on $X,G,H,H\backslash G$, measurable multiplication on $H$,
two-sided Haar measures on $G,H$ and a compatible quotient measure $\nu$.

The image of $\nu$ under $Hg\mapsto g^{-1}Yg$ is finite on compact sets.
The resulting orbital integral is an invariant distribution $D$ supported
on $\overline{G Y}$, with topological support equal to this set. Under
square dilation by $t^2$ its homogeneity factor is $|t|_F^{2n^2}$ in the
convention of `SquareHomogeneous`.

For each neighborhood $U$ of $Y$, a single Schwartz–Bruhat test supported
in $U$ has value one under $D$ and value zero under **every** orbital
distribution represented by `OtherNilpotent Y`. This last condition means
an integral over the stabilizer quotient of a nilpotent whose orbit omits
$Y$, with the measure allowed by `OtherNilpotent`. There is no finiteness
assumption on the collection of other orbits.

This is a derived isolation result for the regular nilpotent terms of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It supplies the support, invariance and test properties used
in the comparison of regular orbital coefficients.
