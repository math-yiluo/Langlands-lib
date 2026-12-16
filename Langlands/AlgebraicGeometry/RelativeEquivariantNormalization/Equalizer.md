# The locus where the action lifts

The predicate `IsLiftLocus` in `Langlands.AlgebraicGeometry.RelativeEquivariantNormalization`
expresses the factorization criterion suggested by the equalizer construction
in `RelativeEquivariantNormalization`. Let $N$ be an ordinary normalization
family on $B$ over $A$. A morphism $i:E\to B$ satisfies this criterion if,
for every cartesian identification of an ordinary family $M$ with the pullback
of $N$ along $t:S\to B$, the following are equivalent.

* The morphism $t$ factors through $i$.
* The family $M$ admits a relative action lifting the given action on $Y$,
  with invariant parameter in $S$.

This is a condition on all test schemes $S$, including nonreduced schemes.
Neither universality of $N$ nor monicity of $i$ enters the definition.

## Construction by an equalizer

Suppose $B\to A$ and $C\to A$ are bijective on geometric points and
$C\to A$ is separated. For two maps $f,g:B\to C$ over $A$, `closed_equalizer`
takes the equalizer in the category of schemes over $A$. Separatedness makes
its inclusion $i:E\to B$ a closed immersion. The proof lifts an ordinary
scheme map $t:S\to B$ equalizing $f$ and $g$ by regarding $S$ as a scheme
over $A$ via $t$. For an algebraically closed field $K$, each $K$-point of
$A$ has one lift to $B$. Its images under $f$ and $g$ lie over the same point,
so injectivity on $C(K)$ makes them equal. The lift therefore factors through
$E$, uniquely since $i$ is a monomorphism. Thus $E\to A$ is bijective on
geometric points.

If the equality $ft=gt$ characterizes the existence of a lift of the action,
`IsLiftLocus.of_equalizer` gives the factorization criterion for $i$.

## The universal family

`IsLiftLocus.exists_universal` assumes that $N$ is universal, $i$ is a
monomorphism and ordinary cartesian arrows between equivariant families
automatically respect the actions. Pull $N$ back along $i$ and equip this
pullback with an action using the criterion. Denote the resulting family by
$P$ and the map of normalizing curves by $u:P.Z\to N.Z$.

For a map $s:S\to E$, pull $N$ back along $is$ and equip this family with
an action by the same criterion. The pullback square for $u$ gives a map to
$P.Z$. Pullback cancellation proves its cartesianness in `lift_cartesian`,
and the hypothesis on arrows gives equivariance. Conversely, any equivariant
family has an ordinary classifying map $t$ which factors through $i$ by the
criterion. Applying `lift_cartesian` again gives a cartesian arrow to $P$.

Finally, `unique_cartesian` composes two such arrows with the cartesian map
from the underlying family of $P$ to $N$. Pasting the squares and using
ordinary universality gives equality of both composites. Cancel $i$ to
identify the parameter maps. The maps of curves then agree after both
projections of the pullback square for $u$, so they too are equal.
