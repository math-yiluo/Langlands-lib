# The descent translations of aligned endoscopic origins

This is a descent calculation for the twisted Levi inclusion in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60 following (1). The two endoscopic spaces here are
models on geometric points with Galois actions. Neither space needs a
rational origin.

Let $L$ be a twisted inclusion over $F$, with linear part $j:M\to G$,
and let $i:J\to H$ be a homomorphism over $F$. `LeviNorm.geomMap`
evaluates such a homomorphism on geometric points. Take geometric norm
charts $n,N$ with identity twists on $J,H$. Write $a,b$ for their
source torus maps on points and $c,C$ for their norm maps followed by
target torus inclusion.

`LeviNorm.AlignedOrigins` compares pinned origins $e,E$ of the two
sources. It requires $E$ to be the origin of $N$ and asks for an
ambient conjugator $x$ and a function $s$ between the source tori on
points with the following properties.

* The twisted inclusion takes $e$ to the twisted conjugate of $E$ by
  $x$ in the convention $x^{-1} E \alpha(x)$.
* $j(a(t))=x^{-1}b(s(t))x$ and $i(c(t))=C(s(t))$ for every $t$.
* For each Galois element $\sigma$ there are inner corrections $v,w$
  returning the respective pinnings and an ambient torus point $u$
  with $xj(v)=b(u)w\sigma(x)$.

`LeviOriginDescentStatement` assumes this alignment for two induced
endoscopic spaces satisfying `SpaceNorm.Independent`, the compatibility
of the torus formula with change of pinned origin. For each $\sigma$
there exists $z\in J(\overline F)$ such that the descent actions on
pairs at the classes of $e,E$ are
$$
[g,e]\longmapsto [\sigma(g)z,e],\qquad
[h,E]\longmapsto [\sigma(h)i(z),E].
$$
The same $z$ works for every $g$ and $h$.
