# Simultaneous signs of the selected real roots

For a relative coroot family \(F\) of length \(n\), restrict each selected
root character to the compact part \(T\) of the initial Cartan. This is
`compactRootValue`. The homomorphism `compactSigns` records the resulting
signs in \(\mathbf F_2^n\), written multiplicatively in Lean. A coordinate
is zero for the value \(+1\) and one for \(-1\). Write \(E\) for its image.

Real roots have real character values by `cartanRootCharacter_im_eq_zero_of_real`.
The values have norm one on \(T\) by `norm_cartanRootCharacter_compactPart`,
so these are the only possibilities. Multiplication of signs gives binary
addition. By `complexAdjoint_eq_cartanRootCharacter_smul` the complexified
positive vector of each real triple transforms by the corresponding character.
Taking the real coefficient gives the action on the real vector. Since
compact conjugation commutes with the dagger involution, its difference
with its dagger, the compact direction, has the same sign. Thus the kernel
fixes every compact direction. It also fixes the entire initial Cartan Lie
algebra and hence satisfies `FixesDirections`.

## Divisibility and the induction criterion

Assume full real points. Let \(P\) be a coroot coarsening with zero Levi
\(M\), let \(W=M^\circ Z(M)\), and take the subgroup \(U\) of
`CayleyCartanComponents`. Then
\[
[U:W]\mid |E|.
\]
Indeed, \(U=W f(B)\) where \(B\) is the compact Cartan subgroup in the
finer zero Levi and \(f\) is its inclusion in \(M\). Normality of \(W\)
and the relative index formula express the left side as the index in
\(B\) of the inverse image of \(W\). The Cartan equivalence \(B\simeq T\)
preserves the underlying ambient elements. The inverse image contains the
kernel of the sign map transported to \(B\) by
`mem_sup_center_of_fixesDirections`. Index divisibility and the first
isomorphism theorem give the result.

For \(n>0\) take irreducible discrete series satisfying relative parity
and the series vector condition, and an imaginary exponent vanishing on
the selected coroots. Exclude each single flip by any ambient element.
Let \(d\) be the complex finrank of the commutant of the original normalized
induction. The per-datum Cayley decomposition follows if the Levi of \(P\)
is the whole group or \((d-1)|E|<2^n\), with natural subtraction. Indeed,
\(E\) is finite and nonempty, so the divisibility gives the inequality
required by `hasCayleyDecomposition_of_cartanComponents`.
