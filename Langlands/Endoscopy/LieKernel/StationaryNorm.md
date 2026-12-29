# Normalized Lie algebra coordinates

The cutoff and Gaussian arguments measure the frequency with the residue-normalized absolute value. Following `LocalField.residueNormalizedMetric`, `fieldNorm` sends the integer value group to the nonnegative reals using the residue cardinality as base. The valued field construction retains the given topology. The absolute value formula gives the ultrametric inequality, and local compactness gives properness. The valuation of the residue characteristic $p$ gives $\|p\|<1$. In characteristic zero this yields the positive exponential radius $\|p\|^{1/(p-1)}$.

As in `WeylConcrete`, choose a closed matrix representation whose coefficients generate the coordinate algebra. Its differential is a topological embedding. Pulling back the entrywise supremum norm makes the Lie algebra an ultrametric normed space with the original module topology. The instances in this module are scoped to keep this choice local to calculations that require it.
