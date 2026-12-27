# Full maps on the dual summands

The additive transport used in `DualSplittingProof` gives a splitting from
`DualImages`. Here `DualImages.splitting` specifies its maps and relates
them to `mapTotal`. This is an internal calculation for the comparison of
full-group operators in AGIKMS, Appendix B.3.

Let $u_i,v_i$ be the original inclusions and projections. The functor in
`DualImages` acts on the ranges of $u_i$. The map into the total object is
the inclusion of the range, while the projection is $v_i$ followed by
`rangeEquiv S i`. Applying the functor and the specified total and part
equivalences gives `inclusion` and `projection`, denoted $u'_i,v'_i$.

`mapTotal_projector` identifies the transport of $u_i v_i$ with $u'_i v'_i$
by functoriality and cancellation of the range equivalence on the target.
The retraction and orthogonality relations follow by evaluating the source
maps on vectors in the ranges and applying the functor. Additivity takes
the sum of the projection idempotents to the identity, proving the total
relation.

For a map between individual summands `mapPart` first moves it to the two
ranges and then applies the functor and the corresponding part equivalences.
For every full-group endomorphism $t$, `mapTotal_block` proves
$$
 v'_k\,\mathrm{mapTotal}(t)\,u'_i = \mathrm{mapPart}_{ik}(v_k t u_i).
$$
Indeed the original block on the ranges factors through the inclusion,
$t$ and the projection. Functoriality and cancellation of the two intervening
total equivalences give the formula, also for distinct $i$ and $k$.
