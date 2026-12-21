# Ordered representatives on the exchanged plane

For the Arthur plane in the exchange of AGIKMS §5.4, the full component
quotient is trivial. The representative still matters for the ordered
endoscopic factors. `Swap.planeRepOf` takes the old representative to
be zero if the current one vanishes and the all-ones vector otherwise.
The quotient condition follows from the triviality on the current
plane and the surjectivity of the swap isomorphism and the quotient map.

To verify the factor order, first consider any presented degree-two
parameter which is not co-tempered. A one-dimensional representation
of the Deligne $\mathrm{SL}_2$ is trivial. Indeed, conjugation by
$\operatorname{diag}(i,-i)$ negates each transvection parameter.
The images commute in dimension one, so the two opposite transvections
have the same image. Writing a transvection as the square of the one
at half its parameter therefore kills it. These transvections generate.
By `coTempered_iff_blocks` some block has nontrivial Deligne action.
Positivity of the block dimensions forces this block to take all of
degree two.

In a swap from a tempered parameter to a non-tempered one, the original
parameter cannot itself be co-tempered, since swapping twice returns
the original class. The preceding argument and temperedness thus give
one block of dimensions $(2,1)$ in the original multiset. In particular
the bad part is empty. Computing the two filters for `planeRepOf` now
gives the whole positive and empty negative multiset at zero, and the
opposite ordering at every nonzero current representative. This is an
internal calculation before the two endoscopic twists.
