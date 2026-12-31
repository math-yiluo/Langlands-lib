# Limit of the exceptional Jordan sum

`jordanMellinConstant` sums the limiting twisted Mellin values of the
compact averages from `KPRankTwoJordanMellinRemainder` over the same finite
set of scalars that fail the local power condition. The set is empty outside
the case of degree two and a real place, giving zero in all those other cases.

`tendsto_jordanMellinRemainder` assumes for each exceptional scalar that
small adèlic translations of the covering orbit test are bounded in norm
by a constant times a common bound for the infinite coordinates of the
translation. The constant and permitted neighborhood may depend on the
scalar. The estimate is uniform in the adèle and compact parameter.

The proof integrates this bound in the compact parameter using
`jordanTranslationBound_integral`. Continuity of the compact average
follows by dominated convergence using a constant bound from compact
support and finiteness of the compact group measure. Its support
lies in the projection of the original compact support. A scalar that
fails to be a power locally cannot be a global power. Its twist is therefore
nontrivial on norm-one idèles. Apply `tendsto_jordanTwistedMellin` to each
compact average and sum the limits. `tendsto_jordanMellinRemainder_of_average`
allows the translation estimate to be given directly for the compact averages.
