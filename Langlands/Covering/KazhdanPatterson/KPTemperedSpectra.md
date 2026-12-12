# Eigenvalue tests and irreducible quotients

The refinement argument for Zou, Lemma 3.19 uses a failure of strictness to
select an actual eigenvalue on a normalized Jacquet module. `exists_bad_cut`
uses finite length and admissibility of every irreducible representation of
the covered Levi to obtain admissibility. In `strict_of_eigenvalues`, each
vector belongs to a finite-dimensional fixed space for an open subgroup.
Centrality preserves the space, so its characteristic polynomial annihilates
the vector. Each root gives an eigenvector in the original module. Thus if
strictness fails, some maximal cut has an eigenvalue of norm at least one.

`quotient_of_eigenvalue` applies the scalar subquotient theorem to the kernel
of the central action minus the scalar. Conversely, `eigenvalue_of_quotient`
uses noninjectivity of this same map for a scalar occurring on an irreducible
quotient of a finite-length module. `acts_of_quotient` descends a scalar
action by surjectivity.
