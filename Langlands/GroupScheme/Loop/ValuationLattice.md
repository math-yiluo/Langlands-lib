# Passing from a valuation quotient to geometric Picard classes

This comparison is used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 3.8.1, p. 48. Let \(M\) be a smooth affine model over
\(K[[t]]\) of \(T\) over \(K((t))\), for algebraically closed \(K\).
Suppose a surjective group homomorphism \(v:T(K((t)))\to\Lambda\) has
kernel the integral points of \(M\).

`picardLaw` constructs the natural commutative group law for a smooth
affine commutative group by using contracted products. Extension of
structure group sends the class of a loop to the class of its image by
`isLoopMap_mapGroupOfTwists`.

For any `PicardLaw`, `loopClassHom` sends a loop to the trivial torsor
with the corresponding frame. The kernel consists of the positive loop
image by the criterion `ofLoop_rel_iff`. Surjectivity follows from
surjectivity on loop cosets, which holds over the geometric ground field.

`valuationEquiv` uses the two surjections from the loop group. By
`loopValuation_ker` they have the same kernel, so their targets are
isomorphic by the first isomorphism theorem. On the class of a rational
point this isomorphism evaluates to the original valuation, as proved by
`valuationEquiv_rational` on quotient representatives. Given discreteness of the
geometric topology of the ind-scheme presentation and a discrete topology
on \(\Lambda\), `valuationHomeomorph` equips this isomorphism with
continuity in both directions. In the valuation application the target is
a finite product of copies of \(\mathbb Z\) in multiplicative notation.
