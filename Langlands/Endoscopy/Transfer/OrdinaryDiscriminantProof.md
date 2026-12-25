# Proof of the ordinary discriminant comparison

`ordinaryDiscriminant` proves `OrdinaryDiscriminantStatement`. The algebraic
part uses the trailing coefficient of $\det(X-(A-1))$ to pass between the
quotient determinant and the torus computation.

## Diagonalization over the splitting field

`diagonal_trailing` writes $A-1$ in an eigenbasis for $A$. The characteristic
polynomial is the product of $X-(d_j-1)$ over the eigenvalues with
multiplicities. By induction and multiplicativity of trailing coefficients,
each $d_j=1$ contributes $1$ from the factor $X$, and every other $d_j$
contributes $1-d_j$ from the constant coefficient.

`split_weyl` collects bases of the weight spaces of a split maximal torus
using `isInternal_weightSpace_of_isSplitTorus`. The collected basis has a
finite index type since the Lie algebra is finite dimensional. Each index
with eigenvalue different from one has nonzero weight and a nonzero weight
space, hence gives a root. Conversely every root has eigenvalue different
from one by regularity. By `splitRootLieLine` its weight space has dimension
one, so the map from the filtered basis indices to the roots is bijective.
Reindexing the product proves the desired formula over the splitting field.

## Transport and absolute value

`moving_ordinary` identifies the differential of ordinary conjugation with
the adjoint operator by `Lie.targetMapLinear_innerIso`. The identity twist
has finite geometric outer order. Semisimplicity therefore gives a nonzero
moving determinant, and `Stabilization.Conventions.ArchOrbital.trailing_moving`
identifies it with the trailing coefficient.

`Presentation.moving` applies `Stabilization.Geometric.weylDiscriminant_localize`
to the isomorphism in the presentation. On the new group the point is the
specified torus point, and `maximalTorusBaseChange` shows that the base change
of the torus is still maximal. The scalar action needed in `split_weyl` is
`adjoint_rationalBaseChangePoint_of_mem_weightSpace`, and finiteness of the
root set follows from `TransferFactor.roots_baseChange_finite`.

For the sign convention of Langlands and Shelstad §3.6, `reverse_product`
exhibits $(-1)^{|R|}$ times the moving determinant as a preimage of the
product of $\alpha(t)-1$. The field embedding is injective, so this is the
value selected by `TransferFactor.descend`. Its absolute value equals that
of the moving determinant. `Presentation.absolute` takes square roots.

Finally, for the nonarchimedean matching coefficient `deltaIV`, the regular
point of `G` is semisimple by the definition of `Regular`, and
`auxiliaryProjection` supplies semisimplicity of the projected point of `H`.
Unfolding `deltaIV`, `sqrtDiscriminant` and `sqrtMovingDet`, applying
`Presentation.absolute` to both points with the residue-normalized absolute
value and casting the real quotient to $\mathbb C$ gives
`TransferFactor.deltaIVOf`.
