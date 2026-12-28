# Weighted germ descent on equisingular geometric distributions

Let $\eta$ be semisimple in $M\subset G$. Write $R=M_\eta$ and
$Y=G_\eta$ for the connected centralizers, and $r,c$ for ordinary
descent on the orbital quotients of $M,G$, respectively. In fixed Haar
coordinates the conclusion of `NoncentralGermDescentStatement` is

$$
 g_M^G(r^*x)=
 \begin{cases}
 c^*g_R^Y(x)& A_G=A_Y,\\
 0& A_G\ne A_Y .
 \end{cases}
$$

This holds for all sufficiently near $x$ in the $Y$-equisingular
geometric support on $R$ near its identity parameter. The neighbourhood
works simultaneously on all tests. Also $r^*$ tends to the ambient
equisingular filter at the specified parameter of $M$.

The model is the proposition in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.4.2, p. 361, used here for
the descent step of Arthur, *A stable trace formula III*, §3, pp. 31,
34. The argument follows Arthur, *The local behaviour of weighted
orbital integrals*, Theorem 8.5 and Corollary 8.7, pp. 266–267, and
the proof of Lemma 9.2, pp. 271–272. The proposition in III.4.2 assumes
ellipticity in $M$. This deduction isolates the following consequences
needed from the geometry, and makes no regular point restriction on $x$.

* `WeightedGermSlice` specifies compatible connected centralizer slices
  and realizations of their ordinary descent equations. It assumes
  preservation of equisingular support locally. It includes a finite
  family of weighted expansions on the centralizer side, the support
  inclusions and top label criterion of `CentralizerGermRowsStatement`,
  and descent of the ambient raw $J$ as the sum on the supplied tests.
  Those tests incorporate the averaging and measure factors of the
  parabolic formula. In the equal split case the full test must obey
  the ordinary descent equations on the regular locus.
* The ambient $J$ has a `RawOrbitalExpansion` with top term $g_M^G$.
  For each proper Levi, `WeightedGermSlice.Proper` allows an absent
  column with vanishing coefficient. In the other case there is a
  centralizer slice at the image of $\eta$ in this Levi. A common
  coefficient in its identity fibre gives the ambient coefficient by
  transposed descent and each corresponding row coefficient by the
  specified linear maps. The singular $J$ identity is required on that
  whole fibre. Agreement of coefficients is only required as a germ.

The theorem deduces the top identity from these inputs. Establishing the
parabolic formulas and the Levi indexing for particular weights, and
supplying proper Levi induction, are separate steps. The split component
criterion compares the group schemes in the ambient group. The result
applies to any semisimple slice with these hypotheses, including the
noncentral case.
