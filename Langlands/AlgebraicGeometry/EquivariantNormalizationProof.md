# The fixed locus of the normalization moduli scheme

`Langlands.AlgebraicGeometry.equivariantNormalization` proves
`EquivariantNormalizationStatement` from `EquivariantNormalization`.
Let $W$ be the given finite group acting on $Y$ over $A$. Write $U$ for
the universal simultaneous normalization over the separated map $p:B\to A$.
For a family $M$ over $a:S\to A$, write $\pi_M:Z_M\to S$ and $u_M:Z_M\to Y$
for `proj` and `toFamily`. The proof uses the uniqueness of **both** maps
in a cartesian comparison with $U$.

## Classifying the transforms

For $w\in W$, postcompose the normalization map of $M$ with the automorphism
$e=\rho(w)\times_A\mathrm{id}_S$ of $Y\times_A S$. In `postcompose`, properness
and birationality survive composition with an isomorphism, using
`IsBirational.comp` and `isBirational_of_iso` for the latter. The projection
$\pi_M$ stays unchanged, hence remains proper and smooth. If $V$ is the
isomorphism open, use the inverse image of $V$ under $e^{-1}$. Restricting
the composite there gives a composite of isomorphisms. On each residue-field
fibre the inverse automorphism induces a homeomorphism, so the new open
still meets that fibre densely.

Consequently `classify` gives a unique pair $(t,f)$ with $pt=a$,
$u_U f=\rho(w)u_M$ and a pullback square with horizontal maps $f,t$
and vertical maps $\pi_M,\pi_U$. Apply this to $U$ itself to obtain
$(\tau_w,g_w)$. The identity pair classifies the identity transform,
and pasting the squares for $z$ and $w$ classifies the transform by $wz$.
Taking second coordinates in the uniqueness equalities gives
$g_1=\mathrm{id}$ and $g_{wz}=g_w\circ g_z$ in `actionLaws`.

For an equivariant $M$ with action $d$ and an underlying cartesian pair
$(t,f)$ to $U$, the two pairs
\[
  (\tau_w\circ t,g_w\circ f),\qquad (t,f\circ d_w)
\]
classify the same transform. In `comparison`, their equality shows that
$t$ is fixed by every $\tau_w$ and that $f$ intertwines the actions.

## The closed locus and its family

`fixedLocus` applies `simultaneousEqualizer` from `ClosedEqualizerFamily`
in the category of schemes over $A$ to the maps $\tau_w$ and the identity.
Separatedness of $p$ makes the equalizers closed. The sum of their ideal
sheaves defines a closed immersion $i:E\to B$. The equalizer condition
and `simultaneousEqualizerLift` give the factorization criterion for any
$t:S\to B$, including nonreduced tests. This construction allows an arbitrary
index type, so the proof needs no enumeration of $W$.

For fixed $t$, `overFixed` takes a cartesian pullback $(M,f)$ of $U$ via
$t$. The maps $g_w\circ f$ and $\pi_M$ determine a unique endomorphism
$d_w$ of $Z_M$ with $f d_w=g_w f$ and $\pi_M d_w=\pi_M$. Checking both
projections proves the group laws. The resulting homomorphism to
endomorphisms over $S$ takes values in units because $W$ is a group.
`MonoidHom.toHomUnits` and `Aut.unitsEndEquivAut` give the action, and
$u_M=u_U f$ gives equivariance. Taking $t=i$ yields $N$ over $E$ and a
cartesian map $n:Z_N\to Z_U$.

## Universality

Suppose an equivariant family maps to $U$ by a cartesian pair $(i r,f)$.
In `factor`, the pullback defining $N$ lifts $f$ to $k:Z_M\to Z_N$ over
$r$. Pullback cancellation (`IsPullback.of_right'`) makes this new square
cartesian. The map $n$ is monic as a pullback of $i$. After composition
with $n$, equivariance of $k$ follows from `comparison` for $M$ and $N$.

For every $r:R\to E$, the map $i r$ is fixed, so `overFixed` followed by
`factor` supplies an equivariant pullback of $N$. Conversely, for any
equivariant test object, `comparison` makes its underlying classifier
fixed. It therefore factors through $i$, and `factor` gives a cartesian
pair to $N$. Composing any such pair with $(i,n)$ gives the unique
underlying pair to $U$. Cancelling the two monomorphisms gives uniqueness
of the pair to $N$. These are the two clauses of `IsUniversal` proved in
`universal`.
