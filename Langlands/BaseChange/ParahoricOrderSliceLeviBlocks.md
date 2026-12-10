# Levi block orders in a parahoric order slice

Let \(B\) and \(C\) be compositions of \(n>0\). For a minimal
representative \(w\) for the corresponding parabolic double cosets,
restrict the coordinate jumps of \(C\) along \(w\) to each block of \(B\).
The jumps on block \(i\) are antitone and give the block shape
`parahoricOrderSliceBlockShape B C w i`. For any uniformizer,
`parahoricOrderSliceBlockSubgroup` identifies the subgroup of the
restricted coordinate chain with the parahoric of this block shape.

`parahoricOrderSliceLeviBlocks` characterizes when a block diagonal
element \(\ell\), conjugated by the permutation matrix of \(w\), belongs
to the order slice with prescribed determinant order \(\operatorname{ord}(a)\).
Membership is equivalent to each \(\ell_i\) belonging to the order of
its block shape and the equation
\[
  \sum_i \operatorname{ord}(\det\ell_i) = \operatorname{ord}(a).
\]
The proof identifies the strict entry conditions on each diagonal
block using the comparisons of restricted jumps. Entries across
distinct blocks vanish. The determinant is unchanged by conjugation
and factors over the diagonal blocks, so additivity of the discrete
order gives the displayed equation. The subgroup identification
uses the coordinate-chain comparison at rotation period one.

This is the block membership calculation in J.-L. Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires: un
lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991),
852–896, Lemmas IV.3–IV.4, pp. 864–866.
