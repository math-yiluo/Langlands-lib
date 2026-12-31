# The central image in a torus quotient

Let $p$ be prime and $F$ a finite extension of $\mathbf Q_p$ with its
canonical topology. Let $H$ be a connected reductive group over $F$, $D$
an $F$-torus, and $q:H\to D$ a homomorphism surjective on underlying
schemes. Write $Q$ for its map on rational points, and $Z=Z(H)(F)$ for the
rational points of the scheme centre. Use the topology on $D(F)$ induced
by its affine points over $F$.

`CentralQuotientStatement` asserts that

* for some integer $n>0$, every $x\in D(F)$ satisfies $x^n\in Q(Z)$,
* $Z$ lies in the abstract centre of $H(F)$, and
* for every subgroup $C$ of $H(F)$ containing $Z$, the subgroup $Q(C)$
  is open and $D(F)/Q(C)$ is finite.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, printed pp. 327 and 329, use the order of the twisting
class $d$ in the finite group $D(F)/q(Z(H;F))$. Taking $C=Z$ gives
that finiteness in the auxiliary extension. The general formulation also
applies to the abstract centre used in representation theory. It isolates
the power condition of `TorusPowersStatement` and requires no lifting of
individual rational points through $q$ itself.
