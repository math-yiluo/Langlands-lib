# Finite assembly of the local perverse columns

This is a derived construction for the column comparison associated with
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4.
It reduces the sum in `HasLocalColumns` to individual local conditions.

For a family $K_i$ in a preadditive category, zero outside a finite
set $S$ of integers, `columnRetract` uses the projections and inclusions
of the biproduct over $S$ where it exists. Outside $S$ both maps are
zero. `IsColumnSum.of_biproduct` uses orthogonality and the biproduct
identity to obtain the column sum. Given a functor $J$ and a test object
$Z$ killed by $J$, maps from $Z$ into the sum are detected by the
projections, and maps to $Z$ by the inclusions. Hence `noBoundary_biproduct`
passes the no-boundary condition from each summand to the sum.

For perverse hearts and a prime $\ell$, `lisseColumns_biproduct` uses
an additive functor $J$ between the hearts. Apply $J$, ordinary
cohomology in each degree, and the equivalence to adic sheaves. The
composite preserves finite biproducts. The finite biproduct of lisse
adic sheaves is lisse, giving local freeness in each degree after
transport back by the equivalence.

Let $g:Y\to X$ be a morphism of schemes with Noetherian underlying
spaces. In `finite_localColumns`, the columns $B_i$ are retracts of
$P_i$ in an ambient perverse sum $C\simeq\bigoplus_i P_i[-i]$ on $X$.
Outside the finite interval of the sum the projection vanishes. The
splitting identity makes $P_i[-i]$ zero there, hence also $B_i[-i]$.
Given $K_i[n-i]\simeq g^*(B_i[-i])$, pullback preserves zero objects
and shifting reflects them, so the same interval works for $K_i$.

`HasLocalColumns.of_summands` assumes finite biproducts in the perverse
heart on $Y$. It uses the regular irreducible quasi-compact locally
Noetherian open of `HasLocalColumns`, with Noetherian underlying space,
a map to a field spectrum, dimension $d$, and generic point over $t$.
Restriction preserves the heart and admits the given intermediate
extension. For a fixed shift with $-k+n=-d$, assume in every degree the
existence of a perverse $K_i$ as above, with no boundary and lisse
cohomology on restriction. The finite biproduct just constructed gives
the required common object and all its column retractions.
