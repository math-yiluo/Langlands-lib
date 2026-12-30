# Matching geometric cocycles with abstract characters

Take a finite Galois splitting field $K/F$ for a torus $T$ and a map
$p:W\to\operatorname{Gal}(\bar F/F)$ with restriction $q$ to $K$.
Let $s$ be a normalized section of $q$ and $r:\ker q\to K^\times$
a homomorphism equivariant under conjugation by $W$. For a character
$\varphi:T(K)\to\mathbb C^\times$, `factorDual` defines the cochain
$Z_\varphi:W\to\widehat T$ by the [section formula](FiniteFactorCharacter.md)
in [finite coordinates](FiniteDualCoordinates.md),
$$
 Z_\varphi(w)(\nu)=\prod_{g\in\operatorname{Gal}(K/F)}
 \varphi\big((g\nu)(r(s(g)w s(gq(w))^{-1}))\big).
$$
`coord_factorDual` proves this identity by computing the coordinates of
the dual point reconstructed from the section sum. The formula implies
multiplicativity in $\varphi$ and the cocycle law in $w$.

`Matches` relates an ordinary cocycle $z$ over $p$ to a character $\chi$
of $T(F)$ if, for every $\varphi$ as above,
$$
 \varphi|_{T(F)}=\chi\quad\Longleftrightarrow\quad
 \exists b\in\widehat T,\ \forall w,\quad
 Z_\varphi(w)=b z(w) (p(w)\cdot b^{-1}).
$$
By `factorDual_conjugate_iff`, evaluating this last equation gives exactly
the quotient condition of `existsUnique_character`. Conversely, a
character witnessing the quotient condition reconstructs $b$.
Consequently `existsUnique_matches` gives a unique such $\chi$ when $T$
is affine, $r$ is surjective, the class of the pushed-out section cocycle
is a Tate class and $z$ is trivial on $\ker r$. This comparison concerns
abstract characters and makes no continuity assertion for $\chi$ or $Z_\varphi$.
