# Paired comparison by extension of ordinary rows

`StableLieFamily.TorusRows` collects the common torus, transported measures
and closed-orbit hypotheses at the reachable rows of one regular parameter.
`torusRowsOfUses` builds this from a compatible chart as in `PairedLocal`
and proofs that the orbits are closed. The resulting `PositiveRow` values
are definitionally the positive-normalized ordinary values.

`PairedRows` uses the two original induced diagrams over one local field
in the same universe as the base field. `PairedAt.of_extensions` gives a
sufficient criterion for the paired comparison at the chosen parameters.
Assume lattice compatibility, a fixed splitting as in `PairedPrimePeeling`,
and the following for all sufficiently large primes $\ell$, with one fixed
$m$. There must be `PairedRows` admitting `PositiveRow.Extension` in
degree $\ell^{2\varphi(m)}$ from each original row, and `Splitting.Peels`
must hold for the two lists of resulting values. These hypotheses include
the ordinary splitting, two block comparisons and auxiliary nonvanishing.

Choose the extension data at those primes and fill the other indices using
the base rows. Apply `PositiveRow.primeDescent` separately to each reachable
row on each side. The resulting descent statements and the block data give
the desired stable equality by `PairedAt.of_prime_peeling`. This derives
the equality conditionally on the stated extension and global inputs.
