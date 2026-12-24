# Rational representatives of Levi cosets

In the proof of I.3.1 (8), p. 55 of Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, a Galois-fixed coset $gM$ is given a
rational representative using $(G/M)(F)=G(F)/M(F)$.
`Langlands.Endoscopy.MW.LeviCosetStatement` expresses that step on points for
any characteristic-zero field $F$.

Let $(P,M)$ be a parabolic pair over $F$ in a connected reductive group $G$.
Write $\Omega$ for an algebraic closure of $F$. `ParabolicPair.geometricLevi`
is the image of $M(\Omega)$ in $G(\Omega)$ under the base change of the Levi
inclusion. We identify points of the Levi with their images below.

* For $x\in G(\Omega)$ the coset $xM(\Omega)$ is fixed by
  $\operatorname{Gal}(\Omega/F)$ exactly when there is $g\in G(F)$ with
  $g^{-1}x\in M(\Omega)$. The fixedness condition is written
  $x^{-1}\sigma(x)\in M(\Omega)$ for every $\sigma$.
* For $g,h\in G(F)$ the condition $g^{-1}h\in M(\Omega)$ is equivalent to
  $g^{-1}h\in M(F)$. In particular the rational representatives of a fixed
  coset form one coset of $M(F)$.

These are assertions about cosets of ordinary groups of points. The
application to twisted conjugacy uses the ordinary group acting by twisted
conjugation and descends a coset of conjugating elements.
