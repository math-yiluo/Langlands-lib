# Pulling Whittaker cells back to the original Lie coordinates

`OrbitPatchCoordinatesStatement` is a change of coordinates for the local
orbital measure calculation used in AGIKMS, Appendix D.4, p. 189. It allows
normalized cells constructed in a matrix space to be used with a distribution
in the original Lie algebra.

Let $G,H$ be topological groups with Borel structures acting on the respective
finite-dimensional spaces $Y,Z$ over a nonarchimedean local field $F$. Use
the module topologies. Fix a topological group isomorphism $b:G\to H$ and a
continuous $F$-linear equivalence $L:Y\to Z$ with $L(gy)=b(g)L(y)$. Suppose
$L$ identifies symmetric nondegenerate bilinear forms $\beta$ and $\gamma$
and takes the additive subgroup $M$ onto $N$. Using the same continuous
nontrivial unitary additive character $\psi$, let $P$ and $Q$ be the respective
annihilators of $M$ and $N$ for these pairings. Let $R$ on $Z$ be the
pushforward of $D$ on $Y$, so $R(\phi)=D(\phi\circ L)$ for all Schwartz–Bruhat
functions $\phi$ on $Z$.

For $x\in Y$, any natural number $d$ and any sequence $t_n\in F^\times$,
assume `OrbitPatch` for $H,Lx,R$ with dimension $d$, scales
`dilationRadius` of $t_n$, and cells $Lx+t_nQ$. Then `OrbitPatch` holds for
$G,x,D$ with the same dimension and scales and cells $x+t_nP$. This includes
the existence of compatible measures and the eventual compact open subgroup
and volume conditions. The statement requires no convergence assumption on
$t_n$ and no openness or compactness hypothesis on $M$ or $N$.
