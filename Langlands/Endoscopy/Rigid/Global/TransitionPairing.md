# Coordinates for the comparison of finite cups

The formula in `Index.identityValue` permits an elementary coordinate version of the auxiliary torus in the comparison of finite cups in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.3. For a level with quotient $Q$, place set $S$ and exponent $N$, use a copy of $\bar F^\times$ for every pair $(q,v)\in Q\times S$. The Galois group translates the first index as well as acting on values.

The map `pairing` evaluates these coordinates with chosen numerators for a character of the band. On $N$-torsion coordinates the result is independent of the integer representatives by `Numerator.pow_eq`, so it gives a point. A place ratio gives coordinates by comparing the translates of $v$ and a fixed $v_0$ by the same $q$. These coordinates have trivial pairing if the ratio is killed by $N$, by change of reference place and `identityMap_norm`.

Reindex the contraction in the finite cup by the output coordinate $r$ instead of the argument $q^{-1}r$. This gives `raw`, whose evaluation is the original finite cup by `identityValue_change`. Write $R_q(y)_v=y(q\dot v,q\dot v_0)$ for the row of a ratio $y$, and $D$ for the chosen two-cochain of roots. Applying the same contraction to $D$ gives the one-cochain
$$B(s)(q,v)=R_q(D(s,s^{-1}q))_v.$$
For absolute Galois elements $\sigma,\tau$ with images $s,t$ in $Q$, substituting the Kummer differential yields
$$\frac{B(s)\,(\sigma B(t))}{B(st)}=\operatorname{raw}(\sigma,\tau)\,R(D(s,t)).$$
The action here sends $y(q,v)$ to $\sigma(y(s^{-1}q,v))$ at coordinate $(q,v)$. The factor $R(D(s,t))$ is retained until after the levels are compared.

The transition `push` is the product over the fibres of the map of Galois quotients, raised to the ratio of exponents and restricted to the smaller place set. It commutes with the action by `transitionMaps_smul`. To evaluate it on torsion, expand the products by fibres. The new places contribute one since the character vanishes there. On the old places `Numerator.fraction_scale` gives precisely the numerator for the inflated character modulo the larger exponent. Thus `pairing_push` realizes transition of band points by this product of coordinates.

## Correcting a cochain

For a cochain $e$ on a larger quotient $Q'$ with values in these coordinates, suppose its differential is killed by $N$. Then $f=e^N$ satisfies
$$f(\bar\sigma r)=f(\bar\sigma)\,\sigma f(r)$$
where $\bar\sigma$ denotes the image in $Q'$. The following direct proof of Hilbert 90 takes account of the permutation of rows. For each $v$, choose an element $x_v$ of the field at the larger level such that
$$g(q,v)=\sum_{r\in Q'} f(r)(q,v)\,r(x_v)$$
is nonzero at $q=1$. Such a choice exists by linear independence of the distinct field embeddings, since all coefficients are units. Reindexing by $r\mapsto\bar\sigma r$ gives $f(\bar\sigma)\,\sigma g=g$. Transitivity on the rows then makes every coordinate nonzero.

Choose $z^N=g$ coordinatewise in the algebraic closure. Multiplying $e(\bar\sigma)$ by $(\sigma z)/z$ leaves its differential unchanged and makes it $N$-torsion. The corrected cochain on the absolute group is locally constant because the quotients are finite and the action on each of the finitely many algebraic coordinates is locally constant.
