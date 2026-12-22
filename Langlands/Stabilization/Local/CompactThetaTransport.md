# Transport of the compact theta maps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.6, pp. 947–950, deduces symmetries of ${}^c\theta$ from the laws for
the ordinary and compact weighted maps. `CompactThetaTransportStatement`
is the common algebraic implication. It uses two systems `C`, `D` as in
`CompactTheta`, with ordinary rows $\phi,\psi$ and solutions $\theta,\eta$ of
VIII.1.5(1).

Let $p$ act on the target spaces, $q_{GH}$ on tests, and $t_{LK}$ on orbital
classes. `OrdinaryChange` and `MatrixChange` say

$$
 p\phi_G=\sum_H\psi_H q_{GH},\qquad
 \sum_L t_{LK} C_L^G=\sum_H D_K^H q_{GH},
$$

where $C_L^G,D_K^H$ denote the compact maps. `TransportStatement` concludes
$p\theta_G=\sum_H\eta_H t_{GH}$. This form allows the several constant terms
in the lemma on p. 948. The coefficient and parabolic identities needed to
supply `MatrixChange` for those terms are separate mathematical inputs.
`ReindexedChange` is the case of a bijection $e$ of Levi sets and a single
$t_L$ from $L$ to $eL$. In this case $p\theta_G=\eta_{eG}t_G$.

`SymmetryStatement` gives the following applications for a fixed index set.

* Changing the special compact subgroup leaves the row unchanged if both
  weighted maps have the common change-of-tests expansion on p. 947. Take
  $p,t,e$ to be the identity, and group the test terms by Levi in $q$.
* For (1), use transport by conjugation on tests, quotients and indices. At
  a fixed ambient index $G$, suppose $t_G=a\,\mathrm{id}$ with $a\ne0$.
  Then $a^{-1}p\theta_G=\eta_G$. For $y\in M(F)$ one has $a=\omega(y)$
  and $p=a\,\mathrm{id}$, so the maps for the two conjugate choices of
  minimal Levi agree. For $y$ in the normalizer and equal rows, the output
  is fixed by $a^{-1}p$ where $p$ is pullback by $\operatorname{ad} y$.
  This is the action of $y^{-1}$ in (2).
* The last clause transfers a pair of commuting identities for single test
  operators to $p\theta_G=\theta_G t_G$. In (3)–(5) these operators are
  multiplication by a function of ambient height, translation by a central
  element under VIII.1.4(7), and multiplication by an affine character.

The hypotheses describe the transformation laws themselves. Realizing them
on groups uses the local weighted character theory for the ordinary maps,
VIII.1.4 for the compact maps, and the action on invariant orbital quotients.
The group-theoretic conjugacy of minimal Levis, the construction of these
operators, and the verification of the input laws are outside this statement.
