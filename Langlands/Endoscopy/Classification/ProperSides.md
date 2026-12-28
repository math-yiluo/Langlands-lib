# Which ordered splits escape proper residual images?

The ordered split of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 uses a representative on the individual good occurrences. The action in §1.10 uses a component quotient. This module relates the multiplicities on the two sides **before** twisting to membership in the residual images **after** quotienting.

At a key $x$, write $P$ for its parameter and $q$ for the quotient map. For a self-dual Levi presentation $p$ let $\iota_p$ denote extension by zero from the residual places. `p.Padded s` means $q(s)=q(\iota_p t)$ for some $t$. `SimpleSides` requires that for every block $b$ fixed by conjugate duality, both $P^+(s)$ and $P^-(s)$ contain at most one copy of $b$. Blocks outside the good part occur with their duals on the positive side. There is no multiplicity restriction here on nonfixed blocks.

## Criterion

Assume `PairRemoval` and `Presents` at a non-tempered key and injectivity of conjugate duality. Then `SimpleSides.iff_no_single` identifies `SimpleSides` with failure of `Padded` for every presentation with one GL block. In fact `SimpleSides.no_padding` rules out every positive presentation, even without those extra assumptions.

For the forward direction, take any presentation. A GL block contributes two copies, so under `SimpleSides` it occurs once on each side. Its negative copy shows that it is good. The count in the parameter leaves no residual copy or second GL block of the same type. This proves `FreshBlocks`. For such blocks, `detect_minus` computes the coordinate of $q(s)$ detected by a GL block as its negative multiplicity modulo two, by writing the count as a sum of indicators. Here that coordinate is one and it vanishes on the residual image. The Arthur element lies in that image. Consequently `SimpleSides.flip` shows that every word over $q(s+s_\psi)$ flips every GL block.

Conversely, take any repeated self-dual block and remove one pair by `PairRemoval.single`. If its class image misses $q(s)$, the presentation cannot be `Covered`, since coverage gives surjectivity. With one GL block this gives `FreshBlocks`. Counting the good places using the presentation equivalence now gives total multiplicity two. If its detected coordinate were zero, lift $q(s)$ to a word. Its only flip would be zero and its component would be a padding. Therefore the negative multiplicity is odd and must be one. The positive multiplicity is one as well. Blocks of total multiplicity at most one satisfy both bounds immediately.
