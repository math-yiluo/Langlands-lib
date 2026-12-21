# Applying the local identity across characteristics

`equalCharPairedTransfer` proves `EqualCharPairedTransferStatement`. The
uniform prime bound gives both group conditions by `WaldspurgerGood.groupGoodAt`.
The residue characteristic comparison and `padicComparison` give the lattice
condition. Use `pairedMatching` to construct the two regular parameter maps,
then `pairedLocalMeasures` in each field to choose a pair of reduction systems
on the entire graph.

`StableLieFamily.reduced_eq` compares the values at matching parameters. On
the integral locus, compare the compact-normalized stable sums and use
`regularTower_eq` for the two towers defined by the chosen charts. The
measures at hand are already reduction measures, so each stable value is the
unique reduction value. On the complement both values vanish. Applying this
argument twice gives simultaneous equality on the matching graph.

Use `PairedLocalIdentity.regular` with the chosen first-field families. For
each second-field parameter, graph coverage gives a corresponding first-field
parameter. The simultaneous equality transfers the regular identity with the
chosen measures. For the original second-field measures use `pairedAtTransfer`
with the same first-field families at that parameter. Its equivalence for the
nonstandard coefficient gives the desired equation directly.
