# Full Jacquet restriction detects segment-supported classes

`localFieldSegmentJacquetDetection` proves
`LocalFieldSegmentJacquetDetectionStatement.{uF,uV} T` for every local-field
package and topological datum `T`. Fix a segment \(\Delta\) of length \(m\)
and cuspidal rank \(r\), the actual supercuspidal representative \(A\) of its
beginning, the uniform shape \(B\) with \(m\) blocks of size \(r\), the
external tensor \(\sigma\) of the segment factors, the normalized induction
\(P\) of \(\sigma\), and the given finite-length witness for \(P\) and
finite-length and short-exactness witnesses for the Jacquet functor \(r_B\).
Write \(J\) for `jacquetOnFactors T B hL hE` and \(v\) for the
composition-factor vector of \(P\). The proof applies the integral-lattice
theorem `effective_of_effective_image_on_support` to \(J\) and \(v\): it
needs effective columns, nonzero columns on the support of \(v\), and
coefficients at most one in \(J v\). The virtual class \(w\), its support
restriction and the effectivity of \(J w\) are then passed unchanged.

## Columns of the Jacquet map

`jacquetOnFactors_factorMap` and `jacquetOnFactors_compositionFactors`
show that \(J\) sends the composition-factor vector of any finite-length
representation to the composition-factor vector of its Jacquet module; they
use that realization of irreducible classes is a left inverse of `factorMap`
(`realize_comp_factorMap`).
For an irreducible \(Q\), `jacquetOnFactors_generator` identifies the column
of \(J\) at the class of \(Q\) with the composition-factor vector of
\(r_B(Q)\), which is effective.

## Nonzero Jacquet descent gives a nonzero column

The private lemma `uniformInductionJacquet_nontrivial` shows that every
nontrivial subquotient \(Q\) of the induction from a quasicuspidal
representation of the uniform Levi has a nontrivial Jacquet module along
the uniform shape. Minimal Jacquet descent, `minimalNonzeroJacquet`,
supplies a shape \(C\) with \(r_C(Q)\) nontrivial and quasicuspidal. If
\(C\) is associated to the uniform shape, `size_eq_of_levisAssociated_uniform`
and `eq_uniform_of_size_eq` show \(C = B\), because all its blocks have size
\(r\). Otherwise `normalizedJacquetSubquotient` makes \(r_C(Q)\) a subquotient
of \(r_C(P)\), and `nonassociatedJacquetSubquotients` shows that such a
quasicuspidal subquotient is trivial, a contradiction.

For a class in the support of \(v\), choose an irreducible representative
\(Q\). By `mem_support_compositionFactors_iff_isSubquotient` it is a
subquotient of \(P\); it is nontrivial because it is irreducible. The tensor
\(\sigma\) is cuspidal, in particular quasicuspidal, by
`tensor_irreducible_cuspidal` with the identity order. Hence \(r_B(Q)\) is
nontrivial, and `compositionFactors_ne_zero_of_nontrivial` shows that its
composition-factor vector, the column of \(J\), is nonzero.

## Scalar separation gives multiplicity at most one

The private lemma `fullJacquet_multiplicity_le_one` bounds every
coefficient of the composition-factor vector of \(r_B(P)\) by one.
`associatedJacquetFiltration`, applied with both shapes equal to \(B\), gives
a filtration of \(r_B(P)\) whose graded pieces are indexed by an
equivalence \(e\) with the minimal permutations conjugating the uniform
Levi onto itself; the piece of index \(i\) is equivalent to the Weyl
transport of \(\sigma\) along \(e(i)\). These pieces are irreducible, since a
transport of the irreducible \(\sigma\) is irreducible
(`JacquetLength.isIrreducible_transport`) and irreducibility is invariant
under equivalence.

`exists_hasScalarCharacter` gives the scalar character \(\omega\) of \(A\).
By `transported_tensor_scalar` with the identity order, the separating
block scalar `separatingScalar` acts on the transport along \(e(i)\) by
\(c(i)\) = `segmentScalar T ω r m (blockPerm F (e i))`, and
`apply_eq_smul_of_equiv` carries this action to the graded piece. The map
\(c\) is injective by `segmentScalar_injective`, `blockPerm_injective` and
injectivity of \(e\). Therefore `compositionFactors_le_one_of_scalarSeparatedSeries`
gives the bound: equivalent graded pieces would have the same scalar.
Through `jacquetOnFactors_compositionFactors`, this is the required bound on
\(J v\).

## Sources

The statement's Markdown records the sources of the result: the ordered
tensor multiplicity calculation of Zelevinsky (1980), Proposition 2.1(a),
and Bernstein and Zelevinsky (1977), §2.13(b)–(c) and §2.14(1). The proof
above reaches the multiplicity bound through the scalar separation of the
geometric-lemma pieces rather than through a computation of their
equivalence classes.
