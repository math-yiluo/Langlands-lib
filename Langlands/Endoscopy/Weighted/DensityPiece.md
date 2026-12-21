# An orbital integral in the coordinates of a unipotent density

The source of this comparison is the separation of a unipotent orbit
and a radical in Arthur, *The local behaviour of weighted orbital
integrals*, §§5–6, pp. 245–253. We use it for the shift in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. `DensityPieceStatement` states two
consequences of specified data over a nonarchimedean local field of
characteristic zero. It does not prove them or assume that every
unipotent orbit admits such data.

## The active part

Fix `DensityData` and joint coordinates `Q` as in `DensityChart`.
Write $p=(x,(x',z))$ for their variable. `DensityActiveStatement`
asserts that for shifts sufficiently near one in general position,
every compact parameter $y$, almost every $p$ for the joint measure,
and almost every $n$ for radical Haar measure, a nonzero value of
`OrbitChart.pull` implies $x\in T$ and $x=x'$. Indeed, the density data
have a support condition in the variable $n'$ defined by
$$ n^{-1}a(b)\xi(x)n=a(b)\xi(x)n'. $$
The first marginal gives compatibility and this support condition
almost everywhere. `RadicalRootsStatement` gives the nonzero determinant
on the generic locus near one. The commuting unipotent part of the
action leaves the determinant of one minus the action unchanged, as in
`RadicalTermsProof`. By `RadicalChangeStatement` the pushforward under
$n\mapsto n'$ is absolutely continuous with respect to radical Haar
measure. Thus the support condition applies in the original variable
as well. Now `Q.agree` gives the coordinate equality.

## The orbital variables

`DensityData.Presentation` specifies a homomorphism $j$ into the acting
group, an orbit map $i$ intertwining conjugation by the radical, and
two factors $r(x)$ and $k(y)$. The map
$$ (y,x,n)\longmapsto H r(x)j(n)k(y) $$
takes $dy\otimes\nu\otimes du$ to the given quotient measure $\sigma$.
The character is trivial on the image of the radical. For generic
$b$ near one the external scalar is a fixed multiple of `R.factor b`.
Almost surely in $x$, conjugating the moving point by $r(x)$ gives
$i(a(b)\xi(x))$, and the test at $g$ equals the original test at
$i(g)$ conjugated by $k(y)$ times the character of $r(x)k(y)$.

`Presentation.Heights` gives a height family $h(n)$ independent of
$x,y,b$. Its negative and the negatives of all the specified
intermediate families are positive orthogonal sets, with `HeightsUnder`
relating each family to $h(n)$. The norms of the extremal vectors
at $n^{-1}$ raised to the normalization exponent are the exponentials
of the negatives of the corresponding weights on $h(n)$. For generic
$b$ near one and almost every $x,n$, the vector formula after the
radical change holds on $T$ for every auxiliary $z$, and the weight
is unchanged on dropping $k(y)$ and then $r(x)$. On $j(n)$ itself
the weight is the modified weight of $h(n)$ with the given root
parameters for all $n$.

`DensityPresentationStatement` assumes a root set and Levi space,
these presentation and height data, and `Denominators` and `Bounds`
for the rational vectors. It concludes `MovingOrbit.Piece` for
$\sigma$. For the quotient map use the first marginal in the product
with $dy$ and $du$. The conjugation and character identities then give
the test in the original variables. On its support the first part
of the statement permits the use of the vector formula at the second
projection. The single family $h(n)$ gives the witnesses in both
`Realizes` and `Corrects`. The compact set of the chart is nonempty
by the density data.
