# Stable geometric evaluation at all heights

Arthur, *A stable trace formula III*, Proposition 3.1(b) and (b′),
pp. 29–30, characterizes the two stable maps by their values on stable
bases. The following linear algebra applies to auxiliary orbital classes
in `AuxiliaryHeight.orbital`, the image of almost compact tests under
the map to all their compact height slices.

For a stable geometric distribution \(\delta\) and a class \(u\), define
\[
   \langle\delta,u\rangle=\sum_b\delta(u_b).
\]
`finite_slices` uses finite semisimple support and induction on the sum
of the corresponding geometric subspaces. On one subspace,
`wrong_height` kills all slices except the height of its parameter.
Hence `pairing` is bilinear. On a regular evaluation it reduces to the
orbital value at that point. In characteristic zero these evaluations
separate the orbital classes by `ext_of_separates` on the full regular
locus. This gives `pairing_ext`.

`RepresentsStableRow` asks for the equality
\(\langle\delta,\epsilon(f)\rangle=U(\delta)(f)\) for every stable
geometric \(\delta\) and every test in the designated subspace.
`representsStableRow_iff_basis` proves equivalence with the equality on an
arbitrary full basis by comparing the two linear forms in \(\delta\).
`RepresentsStableRow.unique` proves uniqueness in any specified orbital
submodule. In particular a zero distribution gives exactly the zero map.
`RepresentsStableRow.comp` pulls the evaluation identity back along a linear map
into the test subspace, for instance the map from tests to their
invariant classes.
