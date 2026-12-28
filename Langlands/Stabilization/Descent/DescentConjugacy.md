# Rational conjugacy fibres after changing base point

`DescentConjugacyStatement` gives the passage between (4) and (5) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.4, pp. 920–921, and applies the component and chamber computations
on pp. 921–922.

Let $y$ be the chosen descent representative. `Chart` specifies the
inclusion at the rational point with descent subgroup $y^{-1}Iy$, together
with its component and normalizer data. The original action can be written
through a surjective map from the absolute Galois group. For instance, both
actions may be the same and this map the identity. The first two conclusions
transport the boundary condition and double equivalence by $z\mapsto y^{-1}z$.

`Conjugate z` means that the inverse action of $y^{-1}z$ on the chosen
point gives a rational conjugate. Suppose a finite set `R` is injective on
double classes and represents every double class giving such a conjugate.
Only coverage over this particular conjugacy class is needed. Thus one may
use the representatives unramified away from $V$ whenever the local
condition holds throughout the conjugacy class, as in VII.8.4(2).

For a class map on `R` identifying the fibre over $c$ by this conjugacy
test, the statement constructs a bijection from the fibre to the double
classes of (5) and specifies its value at every representative. The
component and Weyl statements give

$$
|\operatorname{cl}^{-1}(c)|\,[Z(F):I_y(F)]
   = |\operatorname{Fix}(\mu,\omega)|.
$$

Here $Z$ is the full centralizer at the chosen point and $I_y(F)$ is the
intersection of its fixed points with the new descent subgroup. The
geometric normalizer data, compatibility with the class label and coverage
of that conjugacy class are hypotheses.
