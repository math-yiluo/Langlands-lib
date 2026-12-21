# Proper linear realization of a twist from a matrix recurrence

Let $F$ be a characteristic-zero nonarchimedean local field, $G$ a
topological group, $\sigma$ a continuous group automorphism, and
$\rho:G\to\mathrm{GL}_n(F)$ a homomorphism that is a closed embedding.
Assume that a monic separable polynomial $q=\sum_i q_i X^i$ over $F$
satisfies $q(0)\ne0$, $q(1)=0$ and
$$
  \sum_i q_i\rho(\sigma^i(g))=0\quad\text{for all }g\in G.
$$

`TwistLinearizationStatement` asserts that there exist $m>0$, a
homomorphism $\tau:G\to\mathrm{GL}_m(F)$ and $S\in\mathrm{GL}_m(F)$ with
$$
  \tau(\sigma(g))=S\tau(g)S^{-1}.
$$
Left multiplication by $S$ on the full matrix algebra is semisimple.
The map $g\mapsto\tau(g)$ into that **matrix algebra** is proper.
This latter conclusion matters because compact sets of matrices may
contain singular matrices.

## Origin of the criterion

This is a derived linear algebra construction for semisimple descent
under the finite outer order hypothesis of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.3, p. 5
and I.1.5, p. 8, in the deformation setting of II.1.5, pp. 194–195.
`TwistRecurrenceStatement` describes the recurrence for an algebraic
matrix representation. The present module states the implication from
the recurrence without proof.

To motivate the conclusion, consider the span of sequences
$$
  v(g)_j=(\rho(\sigma^j(g)),\rho(\sigma^j(g^{-1})),1),\qquad j\ge0.
$$
The first $\deg q$ terms determine a sequence in the span, so it is
finite-dimensional. Its shift takes $v(g)$ to $v(\sigma(g))$ and is
annihilated by $q$. Left translation $v(g)\mapsto v(hg)$ acts linearly
by multiplying the first matrix on the left and the second on the right.
The shift intertwines these translations by $\sigma$. Evaluating the
translation operator at $v(1)$ and taking the initial term recovers both
$\rho(h)$ and its inverse. The pair retains properness in ordinary
matrix coordinates.
