# Dominant coordinates for the inverse coset

The involution on compact Hecke tests involves inversion. For the
normalized spherical basis it is useful to have an explicit dominant
representative of the inverse double coset. `kpTraceDualTuple` sends a
tuple $a$ to $b$ with $b_i=a_{r+1-i}^{-1}$ in one-based indexing.

If the absolute values of the entries of $a$ are nondecreasing, those of
$b$ are too, by order reversal for both the indices and the reciprocals.
This operation commutes with powers. The half modulus is unchanged, since
reversing and interchanging the indices in its product preserves the
condition $i<j$ and restores each ratio. In particular the ratio of the
half moduli for the $n$th power and for the tuple is unchanged.

`kpTraceDualTuple.linear` shows that a normalized coset function at
$\operatorname{diag}(b)$ is a coset function at
$\operatorname{diag}(a)^{-1}$ with the original normalization. The
reversing permutation belongs to the integral level, so conjugation by
it preserves both the coset and its assigned value.

`kpTraceDualTuple.cover` does the same for the section at the diagonal
of $b^n$ and the inverse of the section at the diagonal of $a^n$. The
level is the image of a splitting over the integral subgroup. Under the
torus pairing and exponent hypotheses the power section is a group
homomorphism. Conjugation by the split lift of the reversing permutation
acts on this section by permuting its coordinates, by
`kpTorusPowerSection_weyl`. This accounts for the central coordinate in
the covering assertion.
