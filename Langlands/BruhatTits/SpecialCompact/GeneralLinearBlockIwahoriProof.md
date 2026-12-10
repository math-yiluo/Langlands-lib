# Proof of the general linear block Iwahori recovery

`generalLinearBlockIwahoriRecovery` proves
`GeneralLinearBlockIwahoriRecoveryStatement`. For the identity
representation, `pointMatrix` is the rational point equivalence, so
the linear congruence condition is membership in the principal level
subgroup of matrices. The proof applies `exists_linearCongruence_triple`
with the cocharacter whose weights are constant on each block and
strictly decrease between successive blocks. Point transport identifies
the images in the common Levi and the two block radicals. For the
opposite radical it uses the negated weights. The matrix equivalence
preserves multiplication, which gives surjectivity of the ordered
product. Its injectivity is the existing block multiplication theorem.

Each identity neighborhood in positive rank contains a compact open
principal congruence subgroup of positive level. Conjugation by a block scalar
multiplies an entry by the ratio of the two block scalars. At a
nonzero off-block entry of the upper radical the weak-chamber
inequalities make that ratio integral. The same calculation for
inverse conjugation applies to the opposite radical. Both preserve
the ideal conditions on the entries of the matrix and of its inverse,
so both conjugations preserve the required principal level
intersections. Rank zero uses the concrete rank-zero basis result.
