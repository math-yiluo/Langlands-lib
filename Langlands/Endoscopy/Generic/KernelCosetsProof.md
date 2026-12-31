# Proof of the lattice comparison from a common kernel

`kernelCosets` proves `KernelCosetsStatement` under the given
`KernelMatching` hypotheses. Unpacking these supplies the nonzero
scalar \(\gamma\), row bounds, a common kernel with integrable
expansions, and local patches. The proof applies `rowFourier` to
these data and treats any spanning family of target tests first.

The test attached to a coset is its indicator. Expanding the weighted
sum of orbital distributions on the indicator of \(z+L\) gives the row
volume. By `fourierLatticeCoset` its Fourier transform at \(y\) is
\[
  \mathbf{1}_{L^\perp}(y)\,e(y,z)\,\mu(L)
\]
for the chosen bicharacter \(e\) and Haar measure \(\mu\). Evaluating
the row on this function gives exactly its `gauss` entry.

For each source indicator, `rowFourier` provides one target function
whose values agree on all rows. `expand` writes it as a finite sum of
the spanning tests by taking a finitely supported coefficient
function and enumerating its support. Applying the row distributions
gives one set of coefficients valid simultaneously for all rows, which
can then be restricted to any finite set. For the Fourier evaluations,
`criterion` maps the given finite lists to finite sets of tests and
uses the second conclusion of `rowFourier`. Pulling back the two
identities preserves the common row indices and coefficients. The
source Gauss integral retains the factor \(\gamma\) from `rowFourier`.

For a single target, local constancy and compact support give invariance
under translations near zero. `CompactOpenExhaustion.exists_subset`
gives a compact open subgroup of periods. `latticeCosetSpan` then puts
the function in the span of coset indicators. For a product, `exists_eq_sum_tensor`
first reduces to pure tensors. Span induction in each argument of the
bilinear tensor map gives the spanning family of rectangles.

Finally, `Distribution.tensor_apply_tensor` gives the product of the
two volume entries on a rectangle. The two pairings use the same
additive character, so the character of their orthogonal sum is the
product of the two characters. Rewriting the product space measure as
\(d_R\otimes d_S\) by hypothesis allows `bicharacterFourier_prodBilinForm`
to factor the Fourier transform of the rectangle. Evaluating the
tensor distribution now gives the product of the individual Gauss
entries.
