# Modified coefficients with a function on the absolute roots

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.8, pp. 206–207, defines these coefficients by (5), (6)
and the descent formula following (6). Use the absolute root set
$R=\Sigma(T)$, a function $B$ as in `IsRootFunctionB`, and for `a` the
real space of the connected centre of the Levi over a splitting field.
The Euclidean identification of the character and cocharacter spaces
is the one used by `GMFamily.restrictedRoot`.

## Auxiliary groups

For every $\beta$ in `restrictedB R B a`, the geometric point group
`H β` is that of the connected reductive group $G_\beta$ with absolute
roots `multipleRootsB R B a β`. This selection includes the roots of
the Levi. The selection tests the **scaled** restrictions. In contrast,
`ordinaryRootsAt` restricts the selected **original** roots, taking
distinct nonzero values. This gives the ordinary roots on the Levi
centre in $G_\beta$.

`SplitRhoModel` takes the inclusion of the common Levi point group
`M` in this group, its root groups and the rank-one tests of
`ModifiedRho`. The inclusion is injective. MW's example on p. 206
explains why one cannot in general take $G_\beta$ to be a subgroup
of the original group. The geometric realization of the groups, their
root groups and the validity of the pole tests are inputs to this
calculation. The element `u` is taken unipotent in `M`, rational over
the ground field for descent.

## Calculation

For a scaled root $\beta$, first pass to $G_\beta$. In that group the
Levi is maximal and $\beta$ is indivisible among the scaled restricted
roots. Indeed all those restrictions are integral multiples of $\beta$,
and $\beta$ occurs. For its ordinary indivisible counterpart $\beta'$,
the roots $k\beta'$ with $k\geq 1$ that occur are exactly
`rationalRay (ordinaryRootsAt R B a β) β`. Thus `scaledLeading`
computes the first sum in (6) by applying `SplitRhoModel.ordinary`
to the image of `u`.

Selection at $k\beta$ for a positive integer $k$ gives the same
absolute roots whether taken inside $G_\beta$ or in the original
system, since $k\mathbb Z\beta\subseteq\mathbb Z\beta$. Using the
same realizations for these nested selections, `scaledRhoSplit`
therefore performs the subtraction in (6) by the finite recursion
`splitRho` on the distinct scaled restrictions. Finally `scaledRho`
sums the projections of these coefficients for every nonzero root
on the real space `b` of the split component $A_M$. Its value at
zero is outside the descent formula.
