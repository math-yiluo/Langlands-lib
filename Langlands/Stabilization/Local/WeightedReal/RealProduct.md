# Splitting a product at the spectral origin

`RealProductStatement` gives two finite identities for smooth families on the
real spectral space. The spectral convention is $\lambda=i\Lambda$. We use
the Euclidean measures built into `theta` and `thetaHat`.

* For the product $cd$, the value $(cd)_M(0)$ is the sum over faces $Q$ of
  $c_M^Q(0)d'_Q(0)$. The first factor uses only the Levi roots of $Q$ and
  the chambers $Q\cup S$. The second factor is `comparisonPrime`, the limit
  over the locus on which all denominators of the prime sum are nonzero.
* For a Levi $L$ containing $M$, with spectral space $b\subseteq a$, the
  value $d_L(0)$ of the induced family is the sum of these same $d'_Q(0)$
  over the parabolics with Levi component $L$.

The first equality specializes Arthur, *An introduction to the trace formula*,
§17, Lemma 17.4, to the origin by continuity. The second follows by using the
constant first family after induction to $L$. Only chambers contribute there.
These are the spectral identities used in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue I*, II.1.5, pp. 194–195, before the descent of
the orbital integrals. The variable tending to zero here is the spectral
parameter. The group element can be held fixed throughout.
