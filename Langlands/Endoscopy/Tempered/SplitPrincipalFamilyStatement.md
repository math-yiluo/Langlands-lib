# A finite family of principal orbital distributions

`Langlands.Endoscopy.SplitBC.SplitPrincipalFamilyStatement` concerns the
group of points $G$ of a split symplectic or split odd special orthogonal
group of rank $n$ and its Lie algebra $Y$. Work over a $p$-adic field
`K : PadicField.{0} p` with `TopologicalData`. Equip $Y$ with the module
topology. The distinguished element $X$ is a conjugate of the unweighted
opposite simple sum by the split torus. Write $H$ for its stabilizer.
Supply Borel structures on $G,Y,H,H\backslash G$, measurable multiplication
on $H$, two-sided Haar measures on $G,H$ and a compatible measure $\nu$
on the left quotient.

The statement supplies continuity of the action and a finite family of
`OrbitTerm`s, each with weight one. These terms include a representative,
a compatible quotient measure for the same measure on $G$ and absolute
integrability on Schwartz–Bruhat tests. The designated term has point $X$
and gives exactly the prescribed orbital integral with $\nu$ on every
test. The other quotient measures are existential choices.

With $d$ the defining dimension, the representatives all satisfy
$Z^k=0\iff d\le k$ for every nonnegative integer $k$. A point satisfies
this condition exactly when it lies in the orbit of a unique member.
For any distinct indices $i,j$, the distribution at $j$ satisfies
`OtherRegular` relative to the point at $i$. Each distribution is
invariant under conjugation, has support the closure of its orbit and
satisfies `SquareHomogeneous` of dimension $2n^2$. Every neighborhood of
its representative supports a test giving one on that distribution and
zero on every orbital distribution covered by `OtherNilpotent` there.

This is a derived construction for the comparison of regular nilpotent
terms in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It preserves the normalization at the distinguished point
used to extract the Whittaker coefficient.
