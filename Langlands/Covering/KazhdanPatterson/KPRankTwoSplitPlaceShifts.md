# Abel shifts at a finite place

For a number field $F$ and a finite place $v$, `splitPlaceShifts` constructs
`SplitAbelShifts F (padicField v)`. It uses `splitPlaceHom` for the
normalized inclusion $j$ into determinant norm one. For $S\subseteq\{0,1\}$,
the shift $d_S$ is the normalized image of the local diagonal whose entries
are $\varpi^{-1}$ on $S$ and $1$ off $S$.

Write a trace representative as $u t_S$, with $u$ the upper unitriangular
factor and $t_S$ the diagonal having uniformizers on $S$. In rank two,
$u^{-1}$ is a shear with parameter $x$ equal to its upper right entry.
The inverse representative therefore acts on an adelic diagonal $z$ by

$$j(u t_S)^{-1}z = z d_S\, n(z_0^{-1}\iota_v(x)z_1),$$

where $n$ denotes the shear, $z_i$ are the diagonal idèles, and $\iota_v$
is additive inclusion at $v$. `splitPlaceOffset` is the parameter in this
identity. The proof computes the matrices, moves the shear across $z$, and
commutes the two diagonals. The determinant representative instead acts by
$d_{\{0\}}d_{\{1\}}$ and its adjoint by the inverse, as follows by
multiplication of the local entries.

`splitPlaceShifts_diagonal` records the common central multiplier on the
two idèles. At every infinite place and every finite place other than $v$,
the projections of these idèles agree and the offset projects to zero.
These four projection identities follow from the single-place inclusions.
