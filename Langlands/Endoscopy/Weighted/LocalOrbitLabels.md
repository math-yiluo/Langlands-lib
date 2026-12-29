# Geometric labels for the integral cells of a local Lie family

Let $U$ be a local Lie family and $x$ a regular parameter. Assume a rational
chart for the Lie sum data of $U$ at $x$ with level the integral points of the
chosen group model. The `OrbitCell` of this module pairs a Levi class $c$ with
one of its integral double cosets $d$. The test in `RationalOrbitCells` on
$d$ is exactly the lattice test defining `IntegralCosets` in `LocalChamberCells`,
since evaluating the orbit function at the left coset of $g$ gives the inverse
translate by $g$. Thus the chart supplies `geometricOrbits` with this very index
set. Its twist depends only on $c$.

Assume the standard measure normalization. Define `geometricCompact` using
the transported maximal compact for the distinguished class. It lies in the
fixed centralizer. If extension of group elements is a topological embedding
and every Frobenius-fixed group element descends, `RationalOrbitCompact` shows
that every class yields the same subgroup $T$. Consequently the stabilizer
$L_{c,d}$ of the corresponding sample lies in $T$. The equivalence in
`RationalOrbitLevels` applied to the normalized coset model of $c$ identifies
the compact labels of `CompactCellLabels` at $(c,d)$ with $T/L_{c,d}$.
This is `geometricLabels`, valid for every class coefficient function.
The volume formula for those labels gives
$$
\nu_c(\operatorname{region}(c,d))=[T:L_{c,d}].
$$
The index is finite and nonzero by the same stabilizer comparison with the
finite nonempty compact orbit of the normalized model.
