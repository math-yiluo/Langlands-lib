# Group cohomology computed by acyclic resolutions

An algebraic coinduction from the trivial subgroup has zero group
cohomology in positive degrees by Mathlib's Shapiro isomorphism.
An equivariant retraction preserves this vanishing after applying the
group cohomology functor.

For a short exact sequence with degree-one acyclic middle term, the
connecting map out of the last term's invariants is surjective. Exactness
and naturality of the identification of degree-zero group cohomology with
invariants identify its kernel with the image of the middle term's
invariants. This gives `groupCohomologyH1EquivInvariantQuotient`.

`nonempty_groupCohomologyEquivInvariantResolution` considers short exact sequences
\(0\to Z_i\to C_i\xrightarrow{d_i}Z_{i+1}\to0\) whose middle terms \(C_i\) have vanishing
positive-degree group cohomology. It iterates the positive-degree connecting isomorphisms
\(H^{j+1}(Z_i)\cong H^j(Z_{i+1})\) and applies `groupCohomologyH1EquivInvariantQuotient`. So
\(H^{q+1}(Z_0)\) is isomorphic to the invariants of \(Z_{q+1}\) modulo the image under
\(d_q\) of the invariants of \(C_q\). These deductions use the
actual `groupCohomology` long exact sequence rather than changing the
cochain model.
