# Finite tensor slices at a finite place

For two finite realizations, `finiteSliceEvaluation` sends a pure tensor
to the product of its two automorphic functions on the adelic Levi.
Point evaluations separate each realization. The separation theorem for
product functionals therefore gives injectivity of `finiteSliceEvaluation`,
and its range is `finiteSliceProductSpan`. The action `finiteSliceAction`
of the local Levi corresponds to right translation by its adelic insertion.

`HasFiniteSliceSpan` asks that for each element of the standard compact
subgroup the Levi slice of the section, divided by the half modulus,
lie in this product span. For a global `IsSection` satisfying this
condition, `twistedLocalSlice` represents the height-twisted Levi slice
at \(\iota_v(y)k_0\) after division by `levFactor` on the adelic Levi.
Existence follows by factoring \(y\) into a local parabolic matrix
and an integral matrix. Inserting the latter at \(v\) preserves the
standard compact subgroup. The global unipotent invariance removes the
unipotent part of the former, leaving the tensor action of the local
Levi and the scalar `levFactor` on its insertion. Injectivity of
evaluation gives this covariance for the representing tensor.

If \(k_0\) has trivial component at \(v\), local insertions commute
with it. The preimage of a finite adelic right stabilizer of the section,
intersected with the local integral subgroup, gives a uniform open right
stabilizer of `twistedLocalSlice`. A function invariant under such a
subgroup is locally constant and takes finitely many values on the compact
integral subgroup. The module also proves that an adelic argument trivial
at \(v\) can be factored into parabolic and compact factors both trivial
there. The proof removes the component at \(v\) from both factors of an
adelic Iwasawa decomposition.

These are internal consequences of the Library's tensor evaluation,
lemmas on local insertion, and Iwasawa decomposition. They prepare the
finite-place section for the block-swap integral in F. Shahidi, *Fourier
transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), 67–111, (0.1), p. 72, and the factorization
in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. (4) 22 (1989), 605–674, §II.1 and Lemma III.1.
