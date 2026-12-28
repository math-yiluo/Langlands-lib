# Changing the normalization of invariant distributions

Arthur, *A stable trace formula I. General expansions*, §1, pp. 15–19,
(1.4) and (1.6), and §5, pp. 73–76 and 78, uses orbital integrals,
stable sums and transfer coordinates relative to chosen bases. The
choice of vectors in the Jordan decomposition in *A stable trace
formula II. Global descent formulas*, §1, pp. 15–16, motivates the
following change of coordinates.

For a distribution basis \(D\), `DistributionBasis.rescale` replaces
each invariant vector \(A_g\) by \(w_g A_g\), where \(w_g\in\mathbb C^\times\).
It uses `Module.Basis.unitsSMul` in each part, keeping the distribution
spaces, endoscopic basis, stably null tests, semisimple labels and
orbital indexing fixed. Multiplication by a scalar preserves the
support bounds, including the bound on each ordinary orbital form.

The coordinate of any fixed vector at \(g\) is multiplied by
\(w_g^{-1}\). In particular the transfer row has this factor in
column \(g\), while the inverse row at \(g\) acquires the factor
\(w_g\). The proof handles the zero entries outside the given part
using the embedding of that part into the full index type. The
support of each transfer row is unchanged, hence so is admissibility
on the extended basis. Invariant admissibility uses just the unchanged
semisimple label. The ratio expressing the orbital integral for a
fixed lift and quotient measure in the new basis is the old ratio
times \(w_g^{-1}\). No scaling of a positive measure by a complex
number is involved.

`FixesRegular` requires \(w_g=1\) on every ordinary member of every
regular stable class. Then the original regular lifts, integrability
proofs and common measure ratios still give a regular normalization,
including for all the central translates in `CommonRatio`. The ordinary
forms and their stable sums agree pointwise on the regular samples.
Thus the ambient germs agree and exactly the same tests match.
`JordanSlice.GermTransport.rescale` keeps the descendant data fixed.
To compare the transported linear forms on any test, choose a single
descendant test with the matching germ and apply `transport_eval` twice.
