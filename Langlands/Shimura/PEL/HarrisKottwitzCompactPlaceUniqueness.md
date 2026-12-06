# Uniqueness of the compact-place matrix Lie type

The compact factors of Kottwitz's signature product have complexified Lie
algebra \(\mathfrak{gl}_n(\mathbf C)\). The product and the common
infinitesimal character condition occur in Section 1 of *On the λ-adic
representations associated to some simple Shimura varieties* (1992), printed
pp. 655 and 657. Uniqueness at a compact place reduces to the following
finite-dimensional Lie algebra comparison.

`HarrisCompactPlaceUniquenessStatement` states that two finite-dimensional
irreducible \(\mathfrak{gl}_n(\mathbf C)\) actions of common infinitesimal
character are linearly equivalent when \(n>0\). Finite-dimensionality of both
spaces is a premise of the proposition. Without it the conclusion fails: for
\(n=2\), the trivial action on \(\mathbf C\) and an infinite-dimensional
irreducible highest-weight module with the same central character are not
equivalent.

The proof applies `SpecialLinearWeights.exists_highestWeight` to the
\(\mathfrak{sl}_n(\mathbf C)\) restrictions. The common action of the
enveloping generator of the identity matrix fixes the missing scalar in each
diagonal highest weight. The resulting highest weights have weakly decreasing
real parts.

The center acts on each highest vector by its upper Verma character, so the
two characters agree. `VermaShifted.upperCharacter_eq_iff` makes the shifted
coordinate lists permutations of one another. The real parts in each
shifted list are strictly decreasing, so the ordered lists are equal and
the highest weights agree.

Finally the proof orders the matrix units by their adjoint grades for the
diagonal matrix with entries \(-i\), where \(i\) is the coordinate index.
The common diagonal weight and vanishing of the strictly upper triangular
generators give matching scalar actions of all nonnegative-grade matrix units
on the two highest vectors. `exists_intertwiner_of_matching_highest_vectors`
then gives the Lie equivalence.
