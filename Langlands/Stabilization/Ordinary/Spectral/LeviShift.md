# Auxiliary shifts of proper Levi expansions

Arthur, *A stable trace formula III*, §4, pp. 51–54, uses a translated
parameter and a shifted radius for each auxiliary term in (4.6). This
module treats the isometric case of `MultiplierShift`.

Given `S : Shift ρ σ` with isometry $e:V'\to V$ and purely imaginary
translation $\eta$, `S.leviFamily` carries a family with base $b$ and
direction map $u$ to one with base $(b-\eta)\circ e^{-1}$ and direction
map $e\circ u$. The strip bound is unchanged. A Weyl element witnessing
the symmetry of $b$ and fixing $u$ gives one for the transported family
by intertwining and the invariance of $\eta$. The identity
$\overline\eta=-\eta$ gives the required conjugation sign.

The isometry preserves the inner products in the imaginary twists.
Consequently `leviFamily_point` identifies the transported point at
each shift with `S.back` of the original point. By `Shift.transform`,
the restrictions of the two multiplier transforms coincide. Keeping
the same height data therefore gives `leviTerm_value`.

`translated` evaluates the auxiliary family at $t+\|\operatorname{Im}
\eta\|$ on the pushed multiplier. `expansion` uses preservation of
bounded tests to transport a `LeviExpansion` at these nonnegative
radii. The additive radius convention is built into this evaluation.
There is no claim of additivity for general norms of sums.

`comparison` assumes multiplier estimates for the main family and
each auxiliary family, auxiliary expansions in a common real strip,
and a vanishing unordered sum of the main family minus the finite
weighted sum of translated terms. Apply `Shift.estimate` to each term,
combine the expansions and use `LeviExpansion.eventually_estimate`.
This gives `LeviEstimate` for the main family at any specified
nonnegative radius, on all sufficiently wide real strips.
