# Support and invariance of convergent orbital integrals

`Langlands.Endoscopy.Tempered.OrbitSupportStatement` concerns a continuous
action of a topological group $G$ on a locally compact, totally disconnected
Hausdorff space $X$. For $x\in X$ let $H=G_x$ and $p(Hg)=g^{-1}x$. Use Borel
structures on $X$ and $H\backslash G$, measurable structures on $G,H$ with
measurable multiplication on $H$, and a measure $\nu$ on $H\backslash G$
compatible with the group and stabilizer measures in the sense of
`QuotientIntegration.IsCompatible`. The stabilizer measure is right invariant.
Assume $f\circ p$ is integrable for every Schwartz–Bruhat test $f$ and the
distribution $D$ takes $f$ to its integral.

Then $p_*\nu$ is finite on compact sets and $D$ is invariant under the
action. It annihilates tests zero on $\overline{Gx}$, and its topological
support equals $\overline{Gx}$. For every $y\in Gx$ and every neighborhood
$U$ of $y$ there is a test supported in $U$ with $D(f)=1$.

This is a derived result for the comparison of orbital distributions
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. The support and invariance conditions enter the finite orbit
expansion in `CharacterGerm.FiniteCone`. The compact finiteness condition
also occurs in `OrbitalSeparationStatement`.
