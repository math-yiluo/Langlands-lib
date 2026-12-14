# Integral duality from a coherent finite comparison

Fix a finite source $d$ and a specified `CoherentDual` for its finite
Dieudonné realization. `towerPairing` applies `pairedEquiv` to the finite
comparisons. Naturality for transfer supplies the transition equation.
`towerPairing_ev` identifies the level $n$ evaluation with the class of
the integral value divided by $p^n$, modulo the Witt ring.

`withDual` installs this pairing on the integral realization of $d$.
As in `DieudonneTowerDual`, the two operator identities and naturality are
checked after taking all residues. Using the specified pairing keeps its
finite evaluation formula available on the actual Cartier dual tower.

`Skew` requires that the transpose under Cartier evaluation be the negative
of a finite morphism to the dual. For a morphism to the dual tower that
is skew at every level, `towerPairing_alternating` uses `CoherentDual.skew`
to show that each diagonal value coincides with its negative modulo every
level. Separatedness gives the same equality in the Witt ring. Two is
nonzero there by passage to the fraction field, which contains the $p$-adic
field. Cancellation in the integral domain now gives zero, also for $p=2$.
