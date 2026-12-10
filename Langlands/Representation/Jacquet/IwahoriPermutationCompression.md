# Compression by a permutation at Iwahori level

The theorem `compressedAction_permutation_injective` concerns the standard upper
Iwahori subgroup of \(\mathrm{GL}_{m+1}(F)\) over a nonarchimedean local field.
For any smooth complex representation and any permutation matrix \(w\), the map
\(v\mapsto e_I\rho(w)v\) on the \(I\)-fixed space is injective. This is the finite
permutation part of the Iwahori double-coset invertibility argument used in
Borel, *Admissible representations of a semi-simple group over a local field
with vectors fixed under an Iwahori subgroup*, Inventiones Mathematicae **35**
(1976), Lemma 4.7.

For an adjacent transposition \(s\), the proof expands \(e_I\rho(s)v\) as the
mean over the upper-root representatives of \(I/(I\cap sIs^{-1})\). Applying
the compression again gives one summand equal to \(v\), indexed by the zero
residue. For a nonzero residue the rank-one matrix identity writes the
corresponding element \(sus\) in \(IsI\). Compact averaging and the fixedness
of \(v\) identify that summand with \(e_I\rho(s)v\). If the initial compression
vanishes, the second compression is therefore \(v\) divided by the residue-field
cardinality, so \(v=0\).

For a permutation with an adjacent ascent, conjugation carries the corresponding
coset representatives into \(I\). The compression of the product with the
adjacent transposition is then the composite of the two compressions. An
adjacent descent reduces the inversion count, giving the induction from the
identity permutation.
