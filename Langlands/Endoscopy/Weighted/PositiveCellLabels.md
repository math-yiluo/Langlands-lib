# Compact orbit labels in the positive normalization

For a regular parameter $b$ in a local Lie family $U$, let $m_b$ be the order of the maximal compact subgroup modulo the positive subgroup of the stabilizer torus of the pinned rational class. `pinnedOrder` uses the torus of `LocalTranslation`, and positivity follows from the compact order theorem of `ScalarCompactOrder`.

Suppose the measures are standard, so that maximal compact subgroups have mass one. If the Weyl group order is invertible in the separable closure, `positiveCoeff_eq_inv` gives
$$
 U.\mathrm{positiveCoeff}(b,c)=1/m_b
$$
for **every** rational class $c$. For the pinned class use `LocalOrbit.ambient_stabilizer` to identify the stabilizer with the points of its torus and apply `LieSumData.standard_positive_mass` from `PositiveTerms`. To compare with a second class, choose a regular toral representative of $b$. `localStabilizerChart` gives charts of both stabilizers for this representative. `ToralChart.existsUnique_iso` identifies the two tori by their character charts. The chart theorem now gives topological group isomorphisms from the points of a single torus to both stabilizers. Apply `standard_positive_mass` with this same torus twice. The argument applies also to classes with vanishing local integral.

`UnitCoeffLabels` specializes the labels of `CompactCellLabels` to coefficient one for each class. Thus each cell has volume equal to the cardinality of a finite nonempty label space and a common positive real density. `positiveLabels` uses the actual compact orbit labels of `localLabels`. The common density is
$$
 \frac{U.\mathrm{halfDensity}(b)}{m_b}.
$$
The formula for the positive coefficient moves the denominator into the density while keeping the multiplicities unchanged.

The point block of mass one has singleton labels. Product blocks use Cartesian products of labels and multiply their real factors. Subtracting the height of a base chamber leaves the labels unchanged. In particular `UnitCoeffLabels.residual` computes the residual mass in `TwistedCellCounts` for any class map with the trivial character after this subtraction. With scalar $b_0$, field-size parameter $q$, exponent $r$, density $d$ and label space $X_{c,j}$ the mass is $b_0 q^r d\,\# X_{c,j}$.
