# The regular three-place argument with outside valuations

`regularPlaceVanishing` proves `RegularPlaceVanishingStatement`.
For each prime choose the invariant family given by
`localRelativeClassFormation`. It satisfies the relative class formation
axioms and the arithmetic normalization, so `fundamentalClass_exists`
gives a single global family compatible at all the relevant places.

At the first place the embedding of $\mathbb Q_p$ into the completed
base field sends the punctured neighborhood filter at zero into the
corresponding filter of the completion. This supplies non-isolation of
zero. The unique extension of the place gives a bijective decomposition
map. Apply `regularNormTensor` with the specified coordinates at that
place to obtain openness, density and negation stability of $A$, and a
local tensor norm in $A$.

By `fullPlaceApproximation`, the open set $A$ meets the image of the
rational tensor norms at the first place. The condition on $B$ places
the remaining coordinates of that rational norm in $B$. By
`torusTruncation` there is an adelic tensor norm with those same remaining
coordinates and all the required outside valuations zero.

Give the entire group $Z$ of outside valuation tuples the discrete
topology. Enlarge $b$ to $L=(b,\mathrm{outsideValues})$ with target
$R\times Z$. By `torusValuations` the new coordinates are jointly locally
constant on pure tensor norms for each fixed second factor and vanish
on the allowed approximation errors. They also vanish on each of the
three local insertions, since the retained places lie over $V$.

Apply `fullPlaceVanishing` with the open set $B\times\{0\}$, the norm
constructed above and the function $k$ composed with first projection.
Membership of a projected principal tensor in the specified sets gives
precisely the regularity and zero valuation conditions needed to apply
the assumed sum identity. This yields vanishing on $A$.
