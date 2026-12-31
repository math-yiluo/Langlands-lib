# Inner flag for two coordinates

This constructs the inner parabolic for the type A specialization of the rank one reduction in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It uses the homomorphism `LinearSL2.inside` with the ordered indices of the pinning in §1.7.

`merge` puts two distinct coordinates `i,j` in one block and gives every other coordinate a singleton block. `order` puts `i` before `j` in that block. When the indices are consecutive in increasing order, the lexicographic comparison with these two labels recovers the original ordering (`merged_lt`).

In the zero Levi of an outer flag with labels `merge`, `innerFlag` uses the self-adjoint grading with entries `1,-1` at `i,j` and zeros elsewhere. Its exponentials are the images of the diagonal torus with real positive parameter. This supplies Lie algebra membership from the definition and gives the split exponential identity `diagonal`. Unitary elements land in the maximal compact subgroup by `compact`.

For any inner flag with the indicated labels, the upper elementary matrices lie in the unipotent radical. Conversely, the outer Levi imposes block diagonality and the inner radical forces identity on equal labels and zero below. The only entry free to vary is `(i,j)`. `radical_matrix` gives this formula and `coord` identifies the entire radical homeomorphically with the additive field by taking that entry. The trace pairing on the split component is separate from these assertions.
