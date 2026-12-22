# Constant terms of stable compact theta

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.3, p. 959, let $R$ be a Levi of $M$ in the quasi-split
inner setting. The lemma asserts

$$
 ({}^c S\theta^G_M(f))_R
 =\sum_{L\in\mathcal L^G(R)}e^G_R(M,L)\,{}^c S\theta^L_R(f_L).
$$

`Coordinates.StableDescentStatement` is the implication for the systems
of [StableTheta](StableTheta.md) with fixed bottom Levis $M$ and $R$,
respectively. `p` takes the stable constant term at $R$ and `c G L` takes
the ordinary constant term at $L$. The two base rows represent ordinary
compact theta followed by stable projection. The same implication applies
to any rows satisfying the specified input identities.

`Coordinates` supplies Euclidean split spaces and the full fixed dual
centres in a common group. On the Levis selected by `occurs`, `d` and `e`
are `Weighted.descentD` and `Weighted.descentE`. In particular, in the
complementary case $e$ divides $d$ by the index of the ambient fixed
centre in the intersection of the two fixed Levi centres. The coefficients
are zero outside `occurs` so a single finite index can cover the Levis
for all groups in the recursion.

The hypotheses isolate the inputs of the calculation in vol. 1,
II.1.14(ii), pp. 234–238, cited in VIII.2.3.

* The ordinary descent formula with coefficient $d$ comes from VIII.1.6
  and compatibility of projection with constant terms.
* `Reindex` is the finite parameter and coefficient calculation. Include
  the identity parameter with weight one using `Param`. On the left,
  transfer to $G'(s)$ followed by stable descent has weight
  $i_M(G,G'(s))e^{G'(s)}_R(M,L')$. On the right, ordinary descent to $L$
  followed by transfer has weight $d^G_R(M,L)i_R(L,L'(t))$. The projection
  $(s,L')\mapsto(L,t)$ identifies the final Levi, has constant left
  weight on each nonzero fibre, and the fibre size times that weight
  is the right weight. These are the data of II.1.14(3)–(6).
* `Compatible` within `Reindex` requires equality of the two inputs on
  stable classes after the identification. For the identity parameter on
  the left one requires ordinary equality. For contributing proper
  transfers the lower right-hand maps must kill the stable kernels.

The result concerns subtraction on ordinary classes. It requires no
stability of the map at the ambient group. The construction of the
parameter projection and its fibre sizes from dual groups, and the
geometric transfer and ordinary descent inputs, are outside this implication.
