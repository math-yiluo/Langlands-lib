# The Weyl discriminant on a Cartan subalgebra

`exists_regular_exp_fixedSubalgebra_eq_cartan` takes a direction whose Engel
subalgebra is the given Cartan. At sufficiently small nonzero times the same
exponential is regular by `cartanRegularExponential` and has that Cartan as its
fixed Lie subalgebra by `eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet`.

`weylDiscriminant_cartanExponential` shows that the Cartan dimension is the
least index whose coefficient occurs nontrivially on the identity component.
At a small nonzero exponential of a regular Cartan direction, the characteristic
polynomial of `Ad(g) − 1` has order of vanishing equal to that dimension. The
discriminant is nonzero there by `cartanRegularExponential`, so its defining
index is at least that order and at most every index that occurs.

The regular exponential locus is open by continuity of the exponential. For
density, the proof composes the polynomial `weylDiscriminantNumerator` with
the ambient exponential on the Cartan subalgebra. The resulting analytic
function is nonzero at the small regular exponential. If the function vanished
on a nonempty open subset, the analytic identity theorem on the real vector
space would force it to vanish everywhere. The numerator and the discriminant
have the same nonvanishing locus.

Wallach, *Real Reductive Groups I* (1988), §2.4.4, printed p. 63, defines the
regular locus using the coefficient at the Lie algebra rank. The argument
above gives nonvanishing on a dense open set of exponential directions in
each Cartan, including a compact one.
