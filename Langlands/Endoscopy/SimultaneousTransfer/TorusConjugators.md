# Torus conjugators and the kernel in cohomology

The rational classes in a geometric class index columns in the regular
inversion problem of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.4.9, pp. 91–92. We identify the columns
on which characters pulled back from an [enclosing torus](CentralizerTorus.md)
are necessarily trivial. This is a deduction from the cocycle description
of rational classes.

Let $p$ be the base point of a `RegularModel` over $F$, let $Z$ be its
full twisted centralizer, and let $Z\xrightarrow{j}T\xrightarrow{t}G$
factor its inclusion through a maximal torus. `EnclosingTorus.orbit`
is the set of **rational points** $q$ obtained from $p$ by twisted
conjugation by some $t(u)$ with $u\in T(\bar F)$. The conjugator itself
need not be rational.

* `trivial_of_mem` shows that the class of such a $q$ maps to the
  identity under $j_*:H^1(F,Z)\to H^1(F,T)$. Indeed any geometric
  conjugator $x$ used to represent its class differs on the left from
  $t(u)$ by an element of $Z(\bar F)$. Thus $x$ lies in the image of
  $T(\bar F)$. Its cocycle $x\sigma(x)^{-1}$ becomes a coboundary in
  $T$, by injectivity and Galois equivariance of $t$.
* Conversely, assume characteristic zero and affine $G$. Given a class
  killed by $j_*$, `exists_mem` first takes a trivialization of the
  image of a representative cocycle in $T$. Its inverse gives $u$ such
  that $x=t(u)$ realizes the cocycle as $x\sigma(x)^{-1}$ in $G$. This
  product fixes $p$, so conjugation by $x$ gives a Galois-fixed point.
  Affine descent yields the required rational $q$. The factorization
  also proves that the given class is neutral in $H^1(F,G)$.
* Under the same assumptions, `RepresentsClass.iff_neutral` detects the
  identity class by rational twisted conjugacy to $p$. The trivial
  cocycle represents $p$. Conjugacy for equal classes gives one
  direction, and translation invariance and uniqueness of the class
  give the other.
