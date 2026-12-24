# Enumeration of the classical coroot fibres

`classicalCorootLabels` proves `ClassicalCorootLabelsStatement` for the root calculation in the p-adic application of AGIKMS v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

Write $q$ for restriction to the split centre. A standard weight is a signed coordinate, with the additional zero weight for the odd orthogonal dual. By the four shapes in `Coroot.positive_iff`, a positive absolute coroot $r$ is $e_i+b$ with $b$ standard. Equal summands can occur only for a symplectic dual. For a standard Levi of level $l$ in the three kinds considered, $r\cdot l\le 2l_i$. Indeed for $i<j$ both $e_i-e_j$ and $e_i+e_j$ pair nonnegatively with $l$. If $q(r)\ne 0$ then $r\cdot l>0$, since level zero would make $r$ a Levi coroot. Thus $l_i>0$ and $q(e_i)\ne0$.

To recover an unordered pair from its nonzero sum, use the function
$$
T_x(t)=[t=x]-[-t=x].
$$
For the absolute weights, pairing against $y_i=T_x(e_i)$ gives $T_x$ on every standard weight. For restricted weights use $y_i=T_x(q(e_i))$. This vector is fixed by the signed Galois action, by invariance of $q$ under that action and oddness of $T_x$. It annihilates each positive Levi coroot since its two summands have opposite restrictions. Consequently $y$ lies in the split centre, where evaluating $q(a)$ at $y$ gives $T_x(q(a))$ for every standard $a$.

If $x+w=z+t\ne0$ and $x\ne0$, applying the corresponding test gives a positive left side because $w\ne-x$. Thus $z=x$ or $t=x$, and cancellation recovers the other summand. Applying this first to the restrictions orders every decomposition above $\beta=q(r)$ by $q(e_i),q(b)$. Conversely, every pair in those two fibres, allowing equality only for a symplectic dual, sums to an absolute coroot by the signed coordinate lists. It must be positive because its level is $\beta(l)>0$.

Set $\chi=q(e_i)$ and $\chi'=-q(b)$. For $\chi'\ne-\chi$, negating the second summand gives the difference labelling. The absolute test gives uniqueness because interchanging the summands would exchange distinct restrictions. For $\chi'=-\chi$ the same test gives uniqueness up to interchange, including for repeated summands. These are the two enumerations used by `PadicBlockWeightsStatement`.
