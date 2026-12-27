# Extracting orbital integrals from a common expansion

This is a linear algebra construction for comparing singular orbital
integrals. It uses `Scale.interpolates` from `ArchCentralAsymptotics`
and weighted measures from `ArchCentralFibre`.

Write \(A(f)\) and \(B(g)\) for the vectors of integrals `Fibre.eval`
in two finite families \(a_i,b_k\). The hypothesis `Local.MatrixExpansion`
asks for asymptotic expansions of the regular sums on each side, for
every source test \(f\) and every target test \(g\). They use the same
row \(r(t)\), multiplier \(w(t)\), filter and finite ordered scale. The
coefficient vectors in this scale are respectively \(M A(f)\) and
\(N B(g)\). The matrices may be rectangular. The hypothesis includes
the remainder estimates of `Scale.Expands`.

For a nontrivial filter, `MatrixExpansion.coefficient` proves simultaneous
finite interpolation of each pair of coefficients by regular rows.
Indeed the scaled regular row at each parameter is represented by a
single finitely supported coefficient, so the scale theorem applies
on the disjoint sum of the two test spaces. Given a left inverse \(C\)
with \(CN=1\), `extract` takes the linear combination with the \(k\)-th
row of \(C\). Thus `eq_of_matches` gives
\[
  \sum_i (CM)_{ki} A_i(f)=B_k(g)
\]
whenever the tests match. Here matching gives equality at every
regular row, so it also gives equality for the interpolated pair.

`Fibre.scale` puts a scalar in the weight. `Fibre.combine` takes the
disjoint union after scaling. Given integrability of all source
integrands, `combine_eval` computes its integral by linearity and
`MatrixExpansion.interpolates` realizes the left side by one fibre
with coefficients \((CM)_{ki}\). The preceding identity between
values of `eval` itself does not require integrability assumptions.
Applications to convergent orbital integrals must justify convergence
on the relevant fibres. Neither existence of the expansions nor
left invertibility of the target matrix is asserted here.
