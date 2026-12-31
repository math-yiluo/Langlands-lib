# Recovery of the stable and torus terms from two invariant values

`dihedralReflection` proves `DihedralReflectionStatement`. Fix a split
dihedral pair over the class $c$ and a product test $f$. At the chosen real
place the hypothesis on $q$ says that its image under $J$ is the reflection
of the original factor. The ordinary twist is the identity, so it preserves
the complementary level. Applying `jointTensor` to the family with this
one replacement gives a test $u$ at the original level. Since the level
contains the exceptional places, `exists_levelMatching` uses admissibility
to supply matches $g,g'$ at every datum for $f,u$ respectively.

## The two class projections

Write $p$ for the original real test in matrix coordinates. In
`sameRealRegularIntegrals_of_reflection`, take the auxiliary test to be
$p$. The required equality becomes commutativity of the sum of $p$ and
its reflection. The stable compatibility in `RealFactor` and stability
of the split class expansion give equality of the stable class vectors.
By `realTransfer_reflection` the two local transfers are negatives.
Linearity of the map from local transfer to global orbital evaluations,
matching and stability on the torus identify the new torus class vector
with the negative of the old one.

Write $x,x'$ for the invariant values at $c$ on $f,u$, and $y$ for their
common stable value. Let $s$ be the sum of the two torus class values
at `P.first` and `P.second` on $g$. A class in the support at a given
match has nonzero value there, so `SoleFibre` gives `Pair.Only` for
each match. Apply `dihedralClass` with `sl2Coefficient` and the assumed
class identity to both products. The coefficient is $1/4$ and the two
equations are
$$
x-y=s/4,\qquad x'-y=-s/4.
$$
Adding and subtracting gives
$$
y=(x+x')/2,\qquad s=2(x-x').
$$

## Comparison with type (a)

Under `ExchangesSigns`, cyclicity of the operator trace cancels the
continuous linear equivalence and its inverse around the trace-class
operator. Reindex the local trace sum by the permutation of labels. The
unsigned sum stays fixed and the signed sum changes sign. All other
factors are unchanged. Thus the products of unsigned and signed sums
satisfy $U'=U$ and $D'=-D$. The discrete sums weighted by the type (a)
multiplicities in `dihedralClass` are therefore
$$
M=(U+D)/2,\qquad M'=(U-D)/2.
$$
If $x=M$ and $x'=M'$, the projections give $y=U/2$ and $s=2D$.
Conversely, these last two evaluations give $x=M$ and $x'=M'$ by
substitution into $x=y+s/4$ and $x'=y-s/4$.
