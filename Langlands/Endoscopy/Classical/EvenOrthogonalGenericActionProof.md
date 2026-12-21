# Generic action for quasi-split even special orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.genericAction` proves
[`GenericActionStatement`](EvenOrthogonalGenericActionStatement.md) for the matrix model
of quasi-split $\mathrm{SO}_{2m+2}(F)$ over a p-adic field $F$. Its last conclusion,
`FixesGeneric`, says that the self-map $P.\mathrm{map}(A_a)\circ R_a$ fixes every
vector in each generic summand of the given splittings.

## Proof

The proof applies [`genericActionReduction`](EvenOrthogonalGenericActionReductionProof.md)
to [`Tempered.classicalGenericAction`](../Tempered/ClassicalGenericActionProof.md),
using the same twenty universe levels throughout. The second theorem proves the general
conditional comparison. The first specializes it to `standardParabolic Fp flag`,
`unipotent rank disc`, `whittaker rank disc ψW.complex` and `jacquetCell Fp flag`.
It supplies the open-cell hypotheses and the smoothness of the translated representation
inflated to the parabolic.

The comparison retains the transfer and normalization inputs on the factors and the
sum identity on the Levi. It deduces $\omega\circ A_a=\omega$ for every Levi Whittaker
functional $\omega$. For an induction admitting a nonzero Whittaker functional, the
generic-action conclusion also assumes multiplicity one on both inductions, the specified
Jacquet values $\Omega,\Omega_w$ of the same nonzero $\omega$ with $\Omega\ne 0$, and the
Whittaker equation $\Omega_w\circ R_a=\Omega$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 1.8.1(1)
(p. 27, ordinary case), the generic-constituent assumption preceding Theorem D.2.1
(pp. 181–182) and Remark D.2.2 (p. 182). The remark uses the connected group
$\mathrm{SO}_{2n}$ for the orthogonal case. The result here addresses the action on
generic constituents. The determination of the distributional proportionality constant
in Theorem D.2.1 is a separate step.

The registered PDF `agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
