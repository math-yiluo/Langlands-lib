# Choosing the alignment before the matching classes

The torus used for the descent in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.3, p. 142, has to be compatible with the
smaller Levi in §5.4. `IntegralPosition.realign` changes the rational
identification on the twisted centralizer by precomposing with inverse
inner conjugation. The left identification and both geometric torus charts
are unchanged. Naturality of inner automorphisms followed by base change
multiplies the old geometric transporter on the left by the image of the
inverse conjugating point. This is allowed because the comparison here
uses the entire group of geometric points.

`exists_realign` takes a maximally split maximal torus extending to the
specified model of the neutral centralizer. It pulls the torus back along
the right identification and uses `DiagramPinned.exists_placement` in the
rational chamber. After changing the alignment, the resulting composite
map is exactly the original integral torus map. Thus both maximal splitting
and the morphism of integral models are retained.

`exists_positioned_matching` applies this choice to a matching construction.
It uses the geometric class, matching class and common class statements as
hypotheses, and applies `IntegralMatching.exists_at` and
`CommonTwists.exists_of_matching` anew with the adjusted alignment. The
Jordan representative, differential and regular row stay fixed. The new
construction provides the position required by `CommonTwists.exists_positioned`
for all its twists. No invariance of the enumeration under the change of
alignment is assumed.
