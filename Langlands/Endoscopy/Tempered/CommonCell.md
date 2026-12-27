# Proof of the common-cell comparison

`commonCell` proves `CommonCellStatement`. The proof keeps the inducing
Whittaker space $L$ and the Whittaker space $W$ of the full induction
distinct throughout. In particular their abstract isomorphism from
heredity need not come from either analytic family.

## Simultaneous tests

Write $E:w\tau\to\tau$ for the inducing equivalence, $T$ for the normalized
operator and $S=I(E)T$ for the resulting self-intertwiner. For a basis
$\omega_i$ of $L$, choose continued Jacquet values $\Lambda_i$ on the
source and $\Lambda'_i$ on the target, with $\Lambda'_i T=\Lambda_i$.
Set $A_i=\Lambda'_i I(E^{-1})$. Then $A_i S=\Lambda_i$ by cancellation
of the two induced maps. Since $E$ fixes each $\omega_i$, so does $E^{-1}$.

`CellEquations.fixes` extracts the local evaluation formula from the
source continuation for every nonzero functional. For the basis vectors
`CellEquations.simultaneous` also extracts the compact groups and
evaluation formulas from the target continuations. Intersect the source
and target groups, restrict to the
integration domain and impose the kernel of the character there. For a
nonempty finite basis the intersection is compact and open. Closedness of
the domain gives compactness by inclusion in any one target compact group. Its
volume $a$ is finite and positive.

For an inducing vector $v$, `JacquetTest.testSection` constructs a section
whose restriction along the cell equals $v$ on the intersection and zero
elsewhere. After applying $I(E^{-1})$ the same restriction has vector
$E^{-1}v$. In each computation the entire support on the cell lies in
the relevant compact model because the long representative belongs to
that compact group. `JacquetTest.values_of_continuation` evaluates both
integrals as $a\omega_i(v)$. Dividing the section by $a$ gives $f_v$ with

$$A_i(f_v)=A_i(S f_v)=\omega_i(v)$$

for all $i$ at once. The zero-dimensional case follows separately by
subsingleton elimination.

## Detection and transport

`CellEquations.detect` interpolates $\omega_i\mapsto A_i$ to a linear map
$\Phi:L\to W$. Evaluation on $f_v$ recovers $\omega(v)$ from
$\Phi(\omega)$, so $\Phi$ is injective. Finite dimensionality and equality
of dimensions give surjectivity. Write $\ell=\Phi(\omega)$ and
$\ell\circ S=\Phi(\eta)$, using that precomposition by a self-intertwiner
preserves $W$. Evaluation on $S f_v$ recovers $\omega(v)$ as well, so
$\eta(v)=\omega(v)$ for every $v$. This proves invariance of $\ell$.
No linearity in the choice of $f_v$ is used.

`CellEquations.fixes_after` allows an additional map $R$ preserving the
Whittaker space by pullback. It applies the same argument to $S R$ with
the comparison $\Lambda'_i T R=\Lambda_i$. This only needs the local
evaluation formula for $\Lambda_i$ on an open subgroup containing the
long representative, since the target provides the compact model.
`CellEquations.fixes` uses this result with $R$ equal to the identity.

`SignedSource.fullHeredity` uses `signedBlockLines` and the slice isomorphism
with the residual space to give finite dimensionality of $L$.
`Cells.equiv` gives the required isomorphism by Bruhat heredity and
`modelFunctionals` transports it to the generic realization. For any
class admitting a nonzero induced functional, `shiftedRealization` gives
$E$ with the prescribed shifted extension using `shift_sq`. The equality
on $L$ is `shiftedFix`. Applying `CellEquations.fixes` and recasting the
sections back in the table gives the asserted identity for `R.selfMap`.
