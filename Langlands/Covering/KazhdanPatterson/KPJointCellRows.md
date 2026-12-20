# Differentiation of local Hilbert space rows

The cell diagonal in `KPJointCellCutoff` is defined using coefficients on
normalized indicators. This gives a way to recover a spectral pairing when
adjoints of the spectral factors are represented by locally integrable rows.

For a bounded operator $A$ from $L^2(X,\mu)$ to a complex Hilbert space
$E$, `HasLocalRow A u` means that $u$ is locally integrable and that for
each $z\in E$ the function $x\mapsto\langle u(x),z\rangle$ represents
$A^*z$. The formula follows the convention that the inner product is linear
in the second variable. Testing against indicators on sets of integrability
shows that $A$ sends an indicator to the integral of the row. This argument
allows a different null set for each $z$.

For a finite measure on a second countable Borel space, the normalized cell
averages converge to the row almost everywhere in norm. The proof first
handles integrable functions using `KernelDiagonal.ae_tendsto_setAverage_cell`
for the distances to a countable set dense in the essential range. The
triangle inequality and the norm bound on Bochner integrals give convergence
at each point where all these scalar limits hold and all its cells have
positive measure. For a locally integrable function, a countable open cover
reduces to this case. The cells of each point eventually lie in any chosen
open neighborhood of the point.

Consequently, if $A,D$ have rows $u,v$ and a bounded operator $T$ satisfies
$\langle a,Ta\rangle=p(Aa,Da)$ for a continuous function $p$, then
`PeriodCells.diagonal_of_pairing` gives the cell diagonal of $T$ as
$p(u(x),v(x))$ almost everywhere. This is an internal Hilbert space
calculation. The existence of the two rows and the pairing identity are
hypotheses.
