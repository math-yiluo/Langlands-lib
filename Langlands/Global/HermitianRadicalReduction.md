# Additive bounds for the stabilizer of an isotropic vector

`HasCompactAdditiveReduction` means that the same rational additive translation places a pair of real and finite elements of the extended algebra in fixed compact sets. `hasCompactAdditiveReduction` derives this for a finite-dimensional rational algebra from `exists_compact_sub_diagonal_mem`. Use a basis of triples and `frameRow_diagonal` to reduce each row coordinate. Project back onto the first coordinate of each triple.

For units $u$ in compact subsets of the two algebras, `compact_radical_first` bounds the coordinates $uz+p$ simultaneously using a single rational $z$. Apply additive reduction to $u^{-1}p$ and multiply back. `exists_frameRadical_entry` completes $z$ to a rational triangular isometry by using $-\sigma(z)az/2$ as its second parameter.

For an isotropic column $(p,q,1)$ we have $q+\sigma(q)=-\sigma(p)ap$. If $p$ is already bounded, `compact_radical_middle` bounds $q$ by a rational skew translation. Choose $z$ by additive reduction on $q$. Then
$$
q+\tfrac12(z-\sigma(z))=\tfrac12\big((q+z)-\sigma(q+z)-\sigma(p)ap\big).
$$
The right hand side ranges over a continuous image of a compact set in each factor. These formulas use extended coefficients in both factors.
