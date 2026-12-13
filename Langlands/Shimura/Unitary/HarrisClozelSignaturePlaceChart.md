# The signature chart over a CM completion

For each real embedding $τ$ of the totally real field $E$, let $φ=Φ(τ)$ be
the complex embedding of $F$ used by a system of Harris signature charts
and let $v$ be its infinite place. `signaturePlaceChart` identifies the
local division group at $v$ with the complex general linear group, written
as the units of the one-factor matrix algebra. This is a continuous group
isomorphism with continuous inverse.

## Construction

`complexCompletionChart` uses the complex completion isometry and composes
with conjugation if its restriction is the other embedding at $v$. Thus the
result is an algebra isomorphism over $F$ for the scalar action defined by
$φ$. The induced change of affine points followed by the finite-algebra
unit coordinates gives `complexTensorChart`. Its value on a rational point
is the scalar extension of the corresponding unit. This follows by composing
the three maps on coefficients and using naturality of the unit coordinates.

The centre condition of the signature chart gives a complex matrix algebra
chart by `FiniteUnitary.matrixChartOfCenterCompatible`. Composing on units
and evaluating at rational points gives `signaturePlaceChart_rational`.

## Compatibility with the twist

The elements $1⊗x$ for $x$ in the division algebra span the complex tensor
product. They are dense by `span_tmul_subset_closure` since $φ(F)$ is dense
in $ℂ$. The units form an open subspace, and a rational element mapping to
a unit is nonzero and hence invertible. This proves density of rational
points in the local group. On these points the twist is inversion after
the rational involution in tensor coordinates, so the signature involution
identity proves intertwining. Continuity extends that equality to all points
in `isRealFactorChart_signaturePlaceChart`.

`hasAssociatedRealFactors_of_signaturePlaceChart` applies this result to a
family of associated pairs with common bi-invariant Haar measure on the
complex group, assuming the division tests at these places are the pullbacks
and the places belong to the designated finite set.

## Origin

The construction combines the Harris signature chart identities and the
matrix chart of `SymmetricReducedCharpoly` with the affine point functor,
`FiniteAlgebraUnits.affinePointsContinuousEquiv` and the density argument
of `HarrisClozelFibreClosedOrbits`. The completion isometry and the two
possible embeddings at an infinite place are from Mathlib's number field
completion and infinite place theory.
