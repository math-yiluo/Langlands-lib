# Endoscopic Levi charts at a fixed point

`LeviFixedAlignmentStatement` relates two descriptions of the Levi
embedding of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.3, p. 60 following (1). The geometric construction
uses contracted products. Rational coordinates use an automorphism
defined over the ground field at a fixed point.

`LeviNorm.EmbeddingSquare` requires `EmbedsSpace` for a source inclusion
$L$, target homomorphism $i$ and geometric norm charts $n,N$. It also
requires pinned origins $e,E$ and isomorphisms $s,r$ on geometric points
of the source and target tori. The ambient origin $E$ is the one in
$N$. One conjugator $x$ identifies the image of $e$ with $E$ by twisted
conjugation and the source tori via $s$ by ordinary conjugation. The
target tori agree via $i$ and $r$, the square of torus norms commutes,
and the embedding takes $[g,e]$ to $[i(g),E]$.

Take $i$ to be the Levi inclusion of a rational parabolic pair $A$.
Assume that the smaller space is induced and its geometric torus formula
is independent of the chosen pinned origin. Then each Galois-fixed point
$a$ maps to a fixed point $b$. Given twists $\varphi,\theta$ at $a,b$
in the sense of `EndoscopicSpace.AtPoint` and corresponding norm data
in the sense of `SpaceNorm.AtFixed`, the following hold.

* The identity coordinate at $b$ gives an origin for $A$ with restricted
  twist $\varphi$. The inclusion gives a chart of the simultaneous
  normalizer on all tests.
* There is an inclusion $R$ with group map $i$ and identity translation
  such that the two recharted norm diagrams satisfy `LeviNorm.Aligned`
  for $L,R$. The allowed common torus translation accounts for the
  difference between $e$ and the original chart origin of $n$.

No existence of fixed points is assumed or asserted.
