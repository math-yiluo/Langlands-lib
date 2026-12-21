# The fixed Levi summand of the two parameter sums

`LeviParameterSumStatement` compares the inner sums in (2) and (3) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.5, p. 709. The change of index uses vol. 1, I.3.3 (2)–(3),
pp. 61–62. The primed coefficient is the one of VI.6.2, p. 706.

Fix an elliptic Levi datum $E$ with global realization $B$. Let $X$
be the relative character lattice with a finite basis permuted by
the absolute Galois group $\Gamma$, and $i$ its equivariant injection
into the Levi centre characters. Put $Y=X_\Gamma$ and
$T=\operatorname{Hom}(Y,\mathbb C^\times)$. The given twist $\theta$
of $Y$ is compatible with the Levi twist on restriction to the split
lattice. Write

$$\pi:T^\theta\longrightarrow T/(1-\theta)T$$

for `torusParameter θ`. These are the relative torus coordinates of
I.3.3 (2).

`LeviParameterFamily` records representatives over a subset $S$ of the
target of $\pi$. Its inputs express the following conditions.

* Each $y\in S$ has an elliptic ambient datum $D_y$ with global model
  $A_y$ and finite barred automorphism group. Its semisimple element
  is $\iota(z_y)s_0$ with $s_0$ common to the family and $z_y$ in the
  Galois-fixed Levi centre. The two factors commute.
* Evaluation of $z_y$ on $i(X)$ gives a point of $T^\theta$ above $y$.
  Levi central elements mapping into the fixed ambient centre evaluate
  trivially on $i(X)$. Each Weil element has a lift in the endoscopic
  L-subgroup commuting with the image of the fixed Levi centre.
* For each $y$ the restriction $p_y$ from Levi to ambient centre
  characters gives an equivariant short exact sequence with kernel
  $i(X)$. The restriction intertwines the twists after projection to
  the ambient split lattice.

The statement gives finiteness of both $S$ and $\pi^{-1}S$, the
identity $i'_y=|\det(1-\theta)_{\mathrm{mov}}|\,i_y$ on the quotient
by fixed vectors, and for every complex function $f$ on $S$,

$$\sum_{y\in S}i'_y f(y)
  =\sum_{x\in\pi^{-1}S}i_{\pi(x)} f(\pi(x)).$$

Here $i_y$ and $i'_y$ are `iLevi (D y) E` and `iPrimeLevi (c.A y) B`.
The weight and function on the right are pulled back from the chosen
representatives. The result allows any family satisfying the stated
conditions. It does not assert existence or exhaustiveness of a choice
of representatives for a given Levi embedding.
