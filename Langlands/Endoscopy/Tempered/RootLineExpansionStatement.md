# Root coordinates from the invariant pairing

In Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, pp. 185, 187), the bracket and the invariant form give two coefficients on a pair of opposite root lines. `RootLineExpansionStatement` derives a simultaneous choice of coordinates for this comparison.

Let a split maximal torus of a connected reductive group over a characteristic-zero field $K$ have root datum $D$. Fix a ground field $F$, a Galois action on the character lattice, and a finite Galois-stable set $R$ of roots closed under negation. Take an invariant symmetric bilinear form $\beta$ on the geometric Lie algebra $V$. For each root in $R$, choose a nonzero weight vector $E_\alpha$ and a unit $b_\alpha=\beta(H_\alpha,H_\alpha)/2$, where $H_\alpha$ is the coroot vector. Assume the units are even and Galois equivariant. Assume maps $\tau_\sigma$ on $V$ carry the chosen vectors to their translates and transform $\beta$ by $\sigma$.

Let $W$ embed $F$-linearly in the $K$-span of these vectors with pointwise fixed image, using the scalar restriction along $F\to K$. Write $w$ also for its image. There exist even equivariant units $c_\alpha$ and equivariant $F$-linear coordinates $P_\alpha:W\to K$ on $R$ with
$$
 [E_\alpha,E_{-\alpha}]=c_\alpha H_\alpha,\qquad
 w=\sum_{\alpha\in R}P_\alpha(w)E_\alpha.
$$
The coordinates separate vectors and
$$
 \beta(w,v)=\sum_{\alpha\in R} c_\alpha b_\alpha P_\alpha(w)P_{-\alpha}(v).
$$
The indexing functions are total, with conditions imposed on $R$. The statement assumes the geometric vectors and embedding. It requires neither surjectivity onto all fixed vectors nor a dimension formula.
