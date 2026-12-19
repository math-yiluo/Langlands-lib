# Counting points along a group extension

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.8.2 and §4.9.3, describes the affine and abelian parts of the Picard group. The following finite field calculation gives multiplicativity of the group order in the scheme setting of a connected commutative kernel. It supplies a way to split the neutral factor in the product formula of Corollary 8.4.4 when such a sequence is available.

Let $q:G\to H$ be a surjective homomorphism of groups with kernel identified with $K$. Equip $K,G,H$ with compatible automorphisms $U,F,T$. Assume that the Lang map $w\mapsto wU(w)^{-1}$ on $K$ is surjective. If $y$ is fixed by $T$ and $x$ lifts $y$, then $xF(x)^{-1}$ belongs to the kernel. Write it as $wU(w)^{-1}$ via the kernel identification. Now $w^{-1}x$ is fixed by $F$ and still lifts $y$. This proves `exists_fixed_lift`.

Choosing such lifts $s(y)$, the map $(z,y)\mapsto z s(y)$ is bijective from $K^U\times H^T$ to $G^F$. Applying $q$ recovers $y$, and multiplying by $s(y)^{-1}$ on the right recovers the fixed kernel element $z$. The inverse bijection defines `fixedExactEquiv`. The section need not be a homomorphism.

Over a finite field $k$, `card_rationalPoints_of_exact` applies this argument to geometric Frobenius. A surjective map of group schemes locally of finite type lifts geometric points. Its kernel on points is the geometric point group of its scheme kernel, compatibly with Frobenius. Connectedness, commutativity and finite type of that kernel give Lang surjectivity by `commutativeLang`. Descent by `fixedPointEquiv` then gives
$$
  \#G(k) = \#(\ker q)(k)\,\#H(k).
$$
The equality uses `Nat.card` throughout and needs no separate finiteness hypothesis on the quotient. The equivalence also applies to infinite fixed point sets.
