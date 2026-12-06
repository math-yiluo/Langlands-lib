# Fourier regularity of regular subgroup orbital distributions

Let \(A\) be a finite-dimensional semisimple algebra over a characteristic-zero
nonarchimedean local field \(F\). A large subgroup here is an open finite-index
subgroup \(\Gamma\) of \(A^\times\) containing the commutator subgroup.
`SubgroupCompactHoweFinitenessStatement` requires that the
\(\Gamma\)-invariant distributions supported in the closure of the full
conjugacy saturation of any compact \(\omega\subset A\) have a
finite-dimensional image on tests invariant under translation by any open
additive subgroup of \(A\).

`subgroupOrbitalFourierRegularityFromHowe` proves
`SubgroupOrbitalFourierRegularityFromHoweStatement`. Given this finiteness for
all such algebras and subgroups, the Fourier transform of the \(\Gamma\)-orbital
distribution of every regular point of \(A\) has a locally integrable
density. The distribution uses a convergent orbital integral and a
compatible quotient measure as in `SubgroupOrbitalFourierRegularityAt`.

The proof uses strong induction on \(\dim_F A\). For an elliptic regular
point, the commutator condition makes \(\Gamma\) normal, and the subgroup
elliptic theorem applies with the assumed finiteness. Otherwise the point
commutes with a noncentral idempotent and is regular in its centralizer.
This centralizer is a semisimple algebra of strictly smaller dimension.
The induction hypothesis there and subgroup parabolic descent give the
density in \(A\).

The dimension induction is adapted from Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, notes by
DeBacker and Sally, 1999, §1.4, printed pp. 10–11. The subgroup version uses
the elliptic and parabolic steps for the subgroup form of Fourier
regularity in Theorem 4.4, printed pp. 30–31.
