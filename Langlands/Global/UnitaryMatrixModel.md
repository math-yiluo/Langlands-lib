# The signed unitary scheme over the base field

`Langlands.Global.UnitaryMatrixModel` gives equations for a unitary group
and its standard block subgroups over the ground field. It also gives
an algebraic comparison with the p-adic matrix model over a quadratic
field extension. The module uses the same signed form and convention
of linearity as `Langlands.Endoscopy.Classical.UnitaryParabolic`.

## Equations

Let `L/F` be a field extension with a basis `β` indexed by `Fin 2`
and let `σ` be an `F`-automorphism of `L`. In the unitary application
the extension is separable and `σ` is its nonidentity automorphism.
Let `J` be `signedAntidiagonal d F`, with entry `(-1)^i` in row `i`
and column `d-1-i` in zero-based notation. The signed form
`xᵗ J σ(y)` is hermitian for odd `d` and skew-hermitian for even `d`.
The outer coordinate pairs are hyperbolic, giving the quasi-split
model in the number field application.

In `Coord d = Fin d × Fin 2` coordinates the Gram matrix of the
trace of this form is `gram β σ d = J ⊗ traceGram β σ`. For
`k ∈ Fin 2`, `basisScalars β d k` is the realization of the scalar
matrix with diagonal entry `β k`. The construction `groupScheme β σ d`
uses `HermitianIsometry.groupScheme` for these matrices. Thus its
points over an `F`-algebra are invertible base-field block matrices
preserving the base-changed Gram matrix and commuting with both
base-changed scalar matrices. Over a number field it is an affine
group scheme to which `AdelicGroupPoints` and `PlaceGroupPoints`
apply.

## Points over the ground field

`realizeGL` applies the algebra homomorphism `realize` to units. To
recover a unit from a member of `matrixGroup`, the proof applies the
commutant criterion `exists_realize_eq_iff` to both the matrix and
its inverse. Injectivity of `realize` shows that the two lifts
multiply to the identity in each order.

For separable `L/F`, `realizeGL_mem_iff` identifies the condition on
the lift with

\[
g^t J_L\,\sigma(g)=J_L.
\]

Here the coefficients of `J` map to those of `signedAntidiagonal d L`.
The calculation uses `realize_isometry_iff` of `UnitaryRealization`.
Restricting the homomorphism gives `matrixEquiv`, and composing with
the inverse scheme point comparison gives `pointsEquiv` from
`QuasiSplitUnitary.groupOf σ d` to the `F`-points of the scheme.
The linear algebra works for an arbitrary automorphism. Choosing
the identity would change the meaning of the group.

## Flags and p-adic comparison

Let `d = SplitBC.size b n`, where `b` selects the even or odd
dimension, and let `c` be any cuts of `n`. The weight of `(i,k)`
is `-SplitBC.cutLabel b c i` for both `k`. The three schemes
`standardParabolic`, `standardLevi` and `standardUnipotent` impose
the general linear block conditions for this repeated weight.

`realizeGL_entries_iff` tests an entry condition by comparing its
whole two by two block. Taking the comparison matrix to be zero
gives the flag and diagonal block conditions. Taking it to be the
identity gives the upper block unitriangular condition. Equal labels
require the entire corresponding block of the identity, including
the off-diagonal zero entries. The negative sign on weights changes
the comparison `e i < e j` into `lab j < lab i`, as required by
`SelfDualBlocks.IsUpper`.

For p-adic fields `K,E` with `E/K` quadratic, use the conjugation
of `QuasiSplitUnitary` and any `K`-basis `B` of `E` indexed by
`Fin 2`. `padicPointsEquiv` identifies `QuasiSplitUnitary.points K E b n`
with the `K`-points of the scheme defined using `B` and that conjugation.
The three
`padicPointsEquiv_mem_*_iff` lemmas identify the images of the
corresponding scheme maps with `P,M,N` of
`QuasiSplitUnitary.standardParabolic K E b c`. This includes the
empty flag and imposes no restriction on ramification or the prime.
These comparisons are algebraic and use a scheme over the local
field itself. They do not transport a global basis to a completion,
address a split quadratic algebra, or assert continuity.
