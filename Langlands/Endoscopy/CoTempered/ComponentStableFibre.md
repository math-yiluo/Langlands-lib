# The stable comparison on a single induction

This is a conditional application of the folded Euler calculation to the
opposite-induction problem in AGIKMS, Appendix B, §§B.2–B.5. Let \(p\)
be a stable set of removed roots and \(d\) the terminal degree for the
inducing coefficient. The ambient degree is \(m=|p|+d\). The ambient
simple roots are in the universe of the ambient group, as in the rational
chart. The Levi roots can have a different universe.

## The comparison on the outside coset

`ComponentEuler.trace_of_models` takes a connected isomorphism from
the restriction of the full terminal object to the target. Both the
ambient and Levi complexes are assumed to satisfy `ExactTerminal` in
the indicated degrees. The other inputs are the folded Coxeter data,
`FilteredTerms` for the ambient induction, `InducedModels` for the
longest pieces and the target, and the Levi rank, `Computes` and
`StableTerms` for the assigned coefficient. The measure on the Levi
identity component is right invariant as well as Haar.

The restriction isomorphism of the terminal functor and the connected
comparison give target admissibility. `geometricTerms_of_models` supplies
the simultaneous transfer of tests, and `outside_assigned` evaluates
the outside trace of the Levi terminal action using the actual choice
of extension. `trace_of_expansion` then gives the orientation of the cut
times the Levi correction. For the ambient centre ranks \(Z\),
`CenterRanks.normalize` identifies the product with
\[
  \chi(\epsilon)=(-1)^{Z.\mathrm{total}-Z.\mathrm{fixed}},
  \qquad \chi=\texttt{Z.correction D}.
\]

## The old splitting and the full maps

`DualImages.ofStableFibre` assumes the old splitting, its identifications
with the old labels, and the dual labels. Each old label has the rank of
the inducing coefficient, and satisfies `Computes`, `InnerTerms` and
`StableTerms`. The raw terminal equivalence on each part follows from
`assigned_label`. Indeed, the ambient exactness and admissibility pass to
that part by `ExactTerminal.summand`, and its rank is
\(d+(Z.\mathrm{total}+|p|)=m+Z.\mathrm{total}\).

Assume also that the ambient identity component is σ-compact, that the
assigned dual models restrict to pairwise inequivalent irreducibles,
and that the restriction map of the operator model covers the identity
component. Now `ofSourceTrace` determines the outside action through
the given `TerminalComparison`, using the preceding trace equality.
Removing the common character on the functor yields the assigned full
images without a splitting of the target as input. `ofStableFibre_total`
identifies the total map with the same connected comparison on every
vector. `fullEndomorphisms_of_stable_fibre` proves transport of all full
endomorphisms provided the underlying object property is stable under
retracts. These results do not require a deforming family.
