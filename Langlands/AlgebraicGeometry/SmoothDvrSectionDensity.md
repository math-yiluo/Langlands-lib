# Density of integral sections on the generic fibre of a smooth DVR scheme

For an integral smooth Noetherian scheme over a strictly Henselian DVR,
an integral section can meet a given nonempty generic-fibre open and a
given open meeting the closed fibre.

Remove the complement on the generic fibre by deleting its closure in
the total scheme. A generic point of the closed
fibre has stalk dimension at most one. If it belonged to this closure,
it would have a proper generization in the generic complement with the
generic point of the total scheme strictly above that generization.
The dimension bound excludes this. The remaining open therefore meets
the prescribed closed-fibre open. Smoothness and the separably closed
residue field give a rational point on its closed fibre. Henselian
lifting then gives a section of the remaining open.

This implements the generic and closed-fibre selection of sections used
in Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.4 Proposition 2,
printed p. 154.
