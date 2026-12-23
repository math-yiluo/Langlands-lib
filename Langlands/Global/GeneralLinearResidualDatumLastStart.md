# Two successive matched unit gaps

`BoundsUnitStarts L s k` means every pair $(i,j)$ with $i<j$, equal labels
and $s_i-s_j=1$ has $i\le k$. It allows arbitrarily many such pairs
starting at $k$. For a datum packet evaluation, `strict_of_boundsUnitStarts`
proves $\operatorname{Re}s_k<1/2$ whenever $k$ has an earlier index and
bounds all these starts.

The analytic ingredient `strict_of_dyadic_profile` works for an antitone
centre $r$ and `IsDyadicProfile r.val k p`. It requires gaps at least one
at matched pairs and at least two at those starting away from $k$. Start
from the dominant contour for the packet pairing. Choose finite translation
differences at every unmatched dominant pair with multiplier nonzero at
$s$. The regular segments of `HasDominantBounds.pole_segments` retain
precisely the matched denominators. Their far endpoint gives the multiplied
kernel, and `HasPoleSegments.mem_dyadicGram` bounds its grouped entry.
`exists_gram_of_wallMultiplier` gives a new packet family admitting the
same evaluation and satisfying this Gram bound. `strict_of_dyadicGram`
then gives $p\operatorname{Re}s_k<1/2$.

To take $p=1$, put the entries before $k$ at heights
$1+(b+2)(k-i)$, the entry at $k$ at one, and all later entries at zero.
Centre by a common translation. The equal ranks imply the centred values
sum to zero. Since at least one height exceeds the height at $k$ by at
least $b+2$ and all are within one unit below it, the centred height at
$k$ is nonpositive. This gives the required profile and gaps.

Finally `HasDatumPacketEvaluation.successive` gives two matched pairs
$(i,j)$ and $(k,l)$ with $j\le k$ for every $b\ge3$. Otherwise
`HasDatumResonance.exists_cut` gives a cut after the last start $k$ crossed
by every pair. `balanced_cut` forces an earlier index, and `half_step_of_cut`
forces $\operatorname{Re}s_k=1/2$, contradicting the strict bound. This
derivation uses no distinctness assumption on the exponents.
