# Absolute pinnings for a rational parabolic and its Levi

`Langlands.Endoscopy.MW.AdaptedPinningStatement` gives a geometric
preparation for the passage from a parabolic pair to a standard pair
in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.1, pp. 52 and 54–55. The statement makes the
common torus and the face of the ambient chamber explicit.

Let $G$ be connected reductive over a field $F$ of characteristic zero,
let $(P,M)$ be a parabolic pair over $F$, and let $K$ be an algebraic
closure of $F$. There exist a maximal torus $T$ over $F$ common to
$G$ and $M$, an $F$-cocharacter $\nu$ of $T$ with $P=P_G(\nu)$ and
$M=Z_G(\nu)$, and absolute pinnings of $G$ and $M$ over $K$ with this
torus. Here $P_G(\nu)$ uses the limit under conjugation by $\nu(t)$ as
$t$ tends to zero. The two subgroup equalities are expressed by
representability for the given embeddings.

The ambient base makes $\nu$ dominant. Under the embedding of the
Levi root datum on the common character and cocharacter lattices, the
Levi roots are exactly the roots pairing to zero with $\nu$. A Levi
root is simple if and only if its image is simple. `AdaptedPinning.levi`
chooses the Levi pinning using this base. The compatibility required
here concerns the tori and based root data and imposes no equality
between the chosen root vectors.
