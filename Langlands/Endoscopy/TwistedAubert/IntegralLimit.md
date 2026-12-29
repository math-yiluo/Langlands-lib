# Weak limits of truncated integrals

The scalar tests in `SmoothWeakIntegral.HasIntegral` make it useful to pass to a limit without choosing a topology on the representation. These auxiliary results combine the dominated convergence theorem with the finite-dimensional separation argument used in `SmoothWeakIntegral.integrate_of_separating_compact_tests`.

In `tendsto_cutoff_integral`, each truncated integrand at a point is either the original scalar value or zero. The norm of the original integrand is an integrable majorant. Each point is eventually retained, so dominated convergence gives convergence of the prescribed integrals. The cutoff sets need not be nested.

In `tendsto_all_tests`, all the vectors of the sequence and its proposed limit belong to one finite-dimensional subspace. The functionals for which convergence holds form a subspace of its dual. This subspace contains the restrictions of the separating tests. A vector in its annihilator in the double dual is evaluation at a vector killed by every test and hence is zero. Thus every linear functional on the finite-dimensional subspace gives convergence.

Finally `map_of_test_limits` composes each target test with the linear operator. The previous argument gives convergence to its value on the proposed source limit. Uniqueness of scalar limits and separation on the target then identify the image. No finiteness hypothesis is needed on the target.
