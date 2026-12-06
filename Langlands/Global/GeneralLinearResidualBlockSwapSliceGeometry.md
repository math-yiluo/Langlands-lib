# Levi slice coordinates for the ordinary block-swap integral

For an adelic point integral at a finite place, parabolic Iwasawa decomposition
gives a parabolic factor integral there. Its two local Levi blocks are
integral, so their adelic lift is compact. `leviAwayAt` removes this lift from
the Levi factor and the proof absorbs it into the compact factor. The remaining
Levi commutes with every local Levi translation at that place. Conjugation by
the translating Levi preserves the unipotent radical, which acts trivially on
the twisted section.

For the local cell, the point with trivial local component commutes with the
local unipotent and local Levi. Right integral invariance removes the local
compact factor, and left unipotent invariance removes the conjugated radical.
The resulting argument is the product of the translated local blocks and the
original adelic point. Both lemmas use the parabolic Iwasawa and local embedding
formulas in `CuspidalPairEisensteinOneplace` and `CuspidalPairEisensteinOneplaceLaw`.
