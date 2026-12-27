# Local matrices of orbital integrals

Fix a `Local` chart \(L\), finitely many source fibres \(a_i\), target
fibres \(b_k\), and a complex matrix \(T\) with rows indexed by \(k\)
and columns indexed by \(i\). Denote their vectors of `Fibre.eval`
values by \(A(f)\) and \(B(g)\). The condition `Local.FibreMatrix`
asks, for each \(k\), that \((TA(f))_k\) and \(B_k(g)\) be interpolated
together on finite families of tests by the regular rows of \(L\).

This formulation lets a local calculation feed into a product formula
even when different places require different methods of comparison.
`fibreMatrix_regular` uses the identity matrix on the families attached
to a finite list of regular rows, assuming finite-dimensional real
model spaces. `MatrixExpansion.fibreMatrix` uses the matrix \(CM\)
extracted from the common asymptotics in `ArchCentralOrbitalMatrix`
under the hypothesis \(CN=1\) and with a nontrivial filter.

* `select` pulls back the target family by an arbitrary map and takes
  the corresponding rows. In particular, rows may repeat.
* `combine` forms finite linear combinations of the target fibres.
  When the target integrands are integrable for all target tests, this
  corresponds to left multiplication of \(T\). The proof combines
  row interpolations and uses `Fibre.combine_eval`.
* `scale_eq` gives \(B(g)=cTA(f)\) entry by entry when every regular
  target value for \(g\) is \(c\) times its source value for \(f\).
  This follows by applying `Interpolates.scale_eq` to each row.

With finite-dimensional real model spaces and integrability for
every test on the respective fibres, `FibreMatrix.iff_matches`
characterizes the condition by \(B(g)=TA(f)\) on every matching pair.
One implication evaluates the interpolations on that pair. For the
converse the row is realized by a weighted disjoint union of the
source fibres and `Local.samples_iff_matches` applies to this union
and the corresponding target fibre. No existence theorem for
matching tests is required.
