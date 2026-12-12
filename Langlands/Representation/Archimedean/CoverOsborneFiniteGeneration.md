# Osborne finite generation for a finite central cover

Let \(p:\widetilde G\to G\) be a finite central cover of an inner-type real
reductive group, and let \(\pi\) be an admissible irreducible unitary Hilbert
representation of \(\widetilde G\), with admissibility taken on the lifted
maximal compact subgroup. `coverCompactFiniteEnvelopingAction` pulls the
enveloping action on its compact-finite smooth vectors back to the ambient
enveloping algebra using `coverEnvelopingEquiv`. Restricting to the Lie
generators gives `coverCompactFiniteLieAction`.

For a minimal parabolic pair, `coverCompactFinite_exists_stableGenerators`
gives a finite-dimensional generating subspace stable under the compact Lie
algebra and the enveloping center. Finiteness of the cover's connected components and the compact
and ambient Haar measures supply a finite-dimensional generating compact
subrepresentation. The span of its enveloping center images is stable
under both the center and the compact subgroup, since the adjoint
action fixes the center. This span is finite-dimensional by admissibility.
Each center element gives an intertwiner from the generating compact
subrepresentation, so the images lie in the range of evaluation on a basis
in a finite-dimensional intertwiner space.

The resulting subspace has closed image in the Hilbert space. For each
real compact Lie direction, the associated lifted one-parameter subgroup
preserves the subspace. Differentiating its orbit in the closed subspace
shows stability under that Lie direction. Complex linearity then gives
stability under the complex compact Lie algebra.

`coverCompactFiniteFiltration` applies enveloping elements of degree at most
\(m\) to a subspace and takes the span. For a stable generating subspace,
this filtration satisfies an eventual nilradical recurrence through
`ParabolicPair.exists_moduleFiltration_succ_le_of_stable_submodule`.
`coverCompactFinite_nilradicalFinite` uses
`ParabolicPair.finite_nilradicalEnveloping_of_stable_generators` to deduce
finite generation over the minimal nilradical enveloping algebra. This gives
`finiteDimensional_coverCompactFinite_nilradicalCoinvariants` by
`UniversalEnveloping.finite_lieCoinvariants`.
