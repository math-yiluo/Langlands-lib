# Recovering a property from the graded factors

`Langlands.Geometry.Perverse.perverseExtensions` proves
`PerverseExtensionsStatement`. The argument first works in a general
triangulated category with a t-structure $t$.

Shift a truncation triangle by $n$. The upper and lower bounds on its
outside terms both decrease by $n$. Applying upper truncation at the
new cut makes the first arrow invertible, and the source already
satisfies that bound. This gives `shiftTruncLEIso`. The same argument
on the second arrow gives `shiftTruncGEIso` for lower truncation.
Combining the two at shift $i$ and then shifting back identifies
$t^{\ge i}t^{\le i} K$ with the degree zero factor of $K[i]$ shifted
by $-i$.

Suppose $P$ contains zero and is closed under isomorphisms and
extensions. Let $K$ be bounded and assume $P$ holds on each shifted
factor ${}^pH^i(K)[-i]$. The isomorphism `gradedPieceIso` transfers
this hypothesis to $t^{\ge i}t^{\le i}K$ without imposing any shift
invariance on $P$.

Start below a lower bound of $K$, where the upper truncation vanishes.
To pass from $n-1$ to $n$, truncate $t^{\le n}K$ at $n-1$. The first term is
isomorphic to $t^{\le n-1}K$ by applying $t^{\le n-1}$ to the inclusion
of $t^{\le n}K$. The third term is the degree $n$ factor. Extension
stability gives the induction step.

For the lower truncations start above an upper bound and proceed
downwards. Apply the truncation triangle at $n$ to $t^{\ge n}K$.
Its third term is isomorphic to $t^{\ge n+1}K$ by applying $t^{\ge n+1}$
to the projection $K\to t^{\ge n}K$. The identification
$t^{\ge n}t^{\le n}K\simeq t^{\le n}t^{\ge n}K$ puts the factor in
the first position. At an upper bound the upper truncation is
isomorphic to $K$ itself. Finally `middleAmplitude` supplies boundedness
for the middle perverse structure.
