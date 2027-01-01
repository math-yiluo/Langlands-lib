# Open-cell representatives for the cuspidal term

Let $E$ be a $p$-adic field and $W$ a list of $k$ cuspidals of the same rank,
with total rank $n>0$. Write $B$ for the shape of $W$, assumed equal to its
reverse, $P$ for its parabolic and $I$ for the normalized induction attached to
$W$. The complex is built from $I$ of finite length, a continuous involutive
field automorphism over the given base field, and an invertible linear map of
$I$ intertwining the pinned action. The claim concerns the underlying quotient.

`CuspidalSpanningStatement` assumes that in degree $k-1$ all summands except
the one at the cuts of $B$ are zero. It asserts that every section of this
summand has the same image under insertion and terminal projection as a
section with `CuspidalWord.OpenValues`. In other words, at every group
element the Jacquet value of the new section has a representative in $I$
supported on $P w^{-1} P$, where $w$ is the block reversal matrix.
The representative in $I$ may depend on the group element.

This is an internal criterion for applying `GLComplex.compare_reversed`.
If a map into the summand covers sections with open-cell values, then this
assertion and the assumed vanishing make its composite to the terminal
quotient surjective. The criterion separates the role of boundaries from the
construction of such a map and its compatibility with the twist.
