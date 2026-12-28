# Graded wall spectra from signed indices

This construction combines the finite fibres of `LiftScalar.Path.Rays` with
`WallSpectrum` and the trace axes in `RootSpectrum.graded`. The input $b$
assigns each index a positive integer degree and an archimedean wall block.
Each block may itself contain a list of Weil constituents.

`Rays.spectrum b α` lists the terms indexed by the fibre over $α$. The lemma
`spectrum_prod` converts the product of any function on the terms into a
finite product over that fibre by `Finset.prod_map_toList`. It retains
repeated values of $b$. Two specializations compute `detMinusOne` and the
pinned factor at an arbitrary parameter. If each initially positive index
has self-dual scale, `spectrum_scales` proves the corresponding statement on
an initially positive direction by the first sign test.

For compact labels starting at `baseLabel S`, `Rays.graded` uses the spectra
on the initial positive side and extends by duality. Its other input is the
nonzero real normalization of each trace axis. The base lift acts trivially
on the split part. Thus the positivity test in `RootSpectrum.ofPositive`
selects the prescribed spectrum on every initial positive direction, in
particular on every return. This proves `graded_blocks` and gives
`graded_scales`.

For `graded_returnScalar`, take another signed path $T$ with directions $r$
for the same three chambers. Give it factors $f$, and use `r.group f` as
the constant in each direction. If $g(β)$ is the determinant at minus one
of the assigned block on each returning index of $P$, the return scalar is

$$
\left(\prod_{z\in T.\mathrm{returning}} f(z)f(-z)\right)
\left(\prod_{β\in P.\mathrm{returning}} g(β)\right).
$$

The proof separates the two products. It applies `prod_pairs` to $T$ and
uses `spectrum_det` followed by `prod_returning` on $P$. The two fibres need
no common indexing. This allows the reduced roots and the weights of a
classical parameter to be grouped independently.
