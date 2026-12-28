# Correcting the Gram matrix in finitely many steps

For strictly decreasing positive frequencies $k$, `EllipticCorner.exists_moment_isometry` gives an isometry $Q$ with `Columns (alternating m) Q` whose `frequencyForm k Q` agrees with the principal lowering matrix in all negative grades. The construction starts with `momentMatrix k`, using `gram_raises` and `frequencyForm_leading` for the initial bounds. It does not prescribe a determinant.

## One correction

Put $G=QQ^\dagger$, where the dagger denotes transposition relative to the opposite-axis pairing. Define $D=(G-1)/2$. The operation is left multiplication by `correction Q`, namely $1-D$. For signed columns, `Columns.gram_real` verifies reality of $G$ by grouping the two contributions on each plane. Hence `Columns.mul` preserves the column signs. Also $G$ and $1-D$ are self-adjoint for the bilinear pairing.

The new Gram defect is
$$
(1-D)(1+2D)(1-D)-1=2D^3-3D^2.
$$
If the old defect has grade at least $p\ge 1$, `AtLeast.mul` gives grade at least $2p$ for the new defect. This proves `gram_step_bound`.

The frequency matrix $T$ becomes $(1-D)T(1-D)$. Assume $T$ agrees with the lowering matrix in all negative grades. It therefore has grade at least $-1$. Both corrections differ from the identity only in strictly positive grades. `section_entry` gives equality at grade $-1$, and the product bound preserves vanishing below that grade. This proves `frequencyForm_correct`.

## Termination

The induction keeps the weaker bound $n+1$ after $n$ steps. After $2m$ steps the bound exceeds the maximum possible grade difference by `grade_range`. Thus $QQ^\dagger=1$ exactly. Reversing this inverse identity and reading entries gives `EllipticFiltration.Isometry Q` in the column convention.
