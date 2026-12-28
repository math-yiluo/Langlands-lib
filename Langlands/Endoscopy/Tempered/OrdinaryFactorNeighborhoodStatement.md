# One normalization on an ordinary exponential neighborhood

The exponential pullback in AGIKMS Appendix D.3–D.4 compares group transfer with ordinary transfer on the Lie algebra. `OrdinaryFactorNeighborhoodStatement` isolates the normalization determined by the **relative** transfer factors of Langlands–Shelstad §3.7.

Work over a nonarchimedean local field $F$ of characteristic zero with a continuous embedding into its normed ultrametric algebraic closure $K$. Fix connected reductive groups $G,S,H$, an ordinary context $C$ and compatible group factor data $B$. The assumptions on transfer are as follows.

* `RelativeWellDefined C` requires a relative Lie value for each two prescribed diagrams, with all values for the same two pairs equal. This concerns the fixed context $C$.
* `B.AuxiliaryOn d` requires a valid quasi-split choice at some point, with the torus inclusions and embedding of $d$ and the continuity, coherence and pairing conditions of `ToralAuxiliary`. This is assumed for every diagram.
* The ordinary Lie data $D$ satisfy `OrdinaryGeometry C D`. The kernels $P,Q$ for a common additive character satisfy `P.IsKernel` and `OrdinaryComparison K D P Q`.
* `Matching C` requires strong regularity on both sides and the group image relation. `B.Absolute` requires the group factor $\Delta$ to be nonzero and invariant under rational conjugation on matching pairs, with $\Delta(h,g)=\Delta(h',g')r$ for any relative group value $r$ on two such pairs.

Then there is a single $c\in\mathbb C^\times$ such that for all $y$ sufficiently near zero in the Lie algebra of $H$, with $y$ in the rows of $D$, and every $x$ in its image fiber admitting the indicated exponentials,
$$
\Delta(\exp y,\exp x)\,D_H(y)
   = c\,D.\Delta(y,x)\,D_G(x).
$$
Here $D_H,D_G$ denote `lieDiscriminantFactor`. The scalar is independent of the row, the image and the choice of tori. The relative comparison leaves its value undetermined. In particular, identifying the absolute Whittaker normalization requires further input.
