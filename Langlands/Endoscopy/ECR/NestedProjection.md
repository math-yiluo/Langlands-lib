# Attaching a first factor to a two-block class

The ordinary restriction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3 before Lemma C.3.1, selects two prescribed outer factors. This module derives the tensor calculation needed when the three blocks of positive ranks $d,m,d$ are grouped as $d,(m,d)$.

Write $G=\mathrm{GL}_d(E)$ and $H=\mathrm{GL}_m(E)$ for a finite extension $E$ of $\mathbb Q_p$. Let $X$ be a simple admissible representation of $G$ and $y$ a virtual finite-length class for the two-block Levi of ranks $m,d$. The map `attach` tensors $y$ externally with $X$ on the left and pulls back to $(G\times G)\times H$ along `nestedCoordinates`, which sends $((a,c),b)$ to $(a,(b,c))$ in block coordinates. For an admissible irreducible $\tau$ of $G$ and its conjugate dual $\tau'$ for a continuous involution of $E$, `project_attach` gives

$$
\operatorname{pr}_{\tau\boxtimes\tau'}(\operatorname{attach}_X y)
= \begin{cases}
\operatorname{pr}^{\rm right}_{\tau'}(y) & X\simeq\tau,\\
0 & \text{otherwise}.
\end{cases}
$$

The proof first uses exactness of tensoring over $\mathbb C$. Irreducibles on the Levi are admissible, so tensoring with $X$ preserves irreducibility there. Finite-length induction gives the map on exact Grothendieck groups and `attach_class` computes it on actual objects. To compare the two linear maps, `cut_ext` reduces to a simple tensor $Y\boxtimes Z$. The equivalence `rightTensor` and the inverse tensor associator identify its image with $(X\boxtimes Z)\boxtimes Y$. The outer factor matches exactly when $X\simeq\tau$ and $Z\simeq\tau'$, by `outer_pair_iff`. This proves the formula with all multiplicities. The argument uses no Jacquet transitivity hypothesis.
