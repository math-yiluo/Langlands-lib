# Removing central nilpotent translates in subgroup orbital density

`LieAlgebraSubgroupCentralNilpotentDensityReductionStatement` derives a
density criterion for an open finite-index subgroup \(\Gamma\) of the
unit group of a finite-dimensional semisimple algebra \(A\) over a
characteristic-zero nonarchimedean local field. The subgroup contains the
commutator subgroup. The input is density away from all central translates
of the nilpotent cone under the smaller-dimension density hypothesis.
The output uses a test with vanishing regular subgroup orbital integrals
that is annihilated by every \(\Gamma\)-invariant distribution supported
on each individual central translate.

`lieAlgebraSubgroupCentralNilpotentDensityReduction` applies
`exists_test_vanishing_on_central_nilpotents_of_subgroup` to replace the
test by one that vanishes pointwise on the central translates and has
the same values under all \(\Gamma\)-invariant distributions. Restricting
a compatible orbital measure to the subgroup orbit gives a
\(\Gamma\)-invariant distribution, so the replacement also has vanishing
regular subgroup orbital integrals. The input density assertion applies
to the replacement.

The reduction is the subgroup analogue of the passage from Corollary
3.10 to Lemma 3.12 in Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups* (1999), printed pp. 25–27.
