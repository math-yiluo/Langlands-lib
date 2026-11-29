# Coroot commutators of the canonical lifts

Let \(h_i(x)\) be the canonical lift of the \(i\)-th simple coroot in a
central extension of the special linear group with finite kernel exponent
nonzero in the field. Its diagonal entries on the two adjacent positions
are \(x,x^{-1}\). If \(d\) is the ratio of its diagonal entries on the
positions of the \(j\)-th root, exact conjugation of root Weyl words gives
\[
h_i(x)h_j(y)h_i(x)^{-1}=h_j(dy)h_j(d)^{-1}.
\]
The commutator is the inverse of the \(j\)-th coroot multiplication
defect at \((y,d)\). For \(i<j\), the ratio \(d\) is \(x^{-1}\) when
\(j=i+1\), and is \(1\) when \(j>i+1\).

`powerCorootSymbolRelations` uses bimultiplicativity and skew symmetry
of the symbol to deduce the increasing-pair law from the same-coroot
kernel evaluation. `powerBruhatKPCocycle` takes the factor cocycle of the
constructed Bruhat section, pushes out the kernel, pulls back along the
determinant embedding, and applies the twist. Its diagonal formula is
`powerBruhatKPCocycle_diagonal`. That formula takes the same-coroot
kernel evaluation by the inverse Hilbert symbol as an input.

The conjugation and kernel relations are those of Banks, Levy, and
Sepanski, *Block-compatible metaplectic cocycles*, §1, printed
pp. 134–138 (PDF pp. 4–8). The diagonal formula is the twisted version
of §3, Lemma 1, printed pp. 146–147 (PDF pp. 16–17).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
