# Small representatives in a fixed torus diagram

The local comparison used in AGIKMS Appendix D.3–D.4 requires a neighborhood on which the group exponential and the toral transfer factor computations apply together. `SmallToralTripleStatement` supplies the topological step for one ordinary diagram.

Fix a diagram $d$ over a nonarchimedean local field of characteristic zero with connected reductive $H$. Choose neighborhoods $U,V$ of zero in the Lie algebras of $G,H$, respectively. Let $P$ be any condition holding near zero in the Lie algebra of the middle torus of $d$.

For all $y$ sufficiently close to zero, all rational $h\in H(F)$ and every `Generic.ToralTriple` on $d$ at $(\operatorname{Ad}(h)y,x,z)$, we have $x\in U$, $\operatorname{Ad}(h)y\in V$ and $P(s)$ for the common coordinate $s$ in the middle torus. The requirement that the triple use the fixed diagram restricts the conjugates under consideration. The neighborhood of $y$ is independent of the choice of $h$ and of the triple.
