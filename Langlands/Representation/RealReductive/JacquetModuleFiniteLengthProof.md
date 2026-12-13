# Finite length of the contravariant Jacquet module

`jacquetModuleFiniteLength` proves `JacquetModuleFiniteLengthStatement`.
Let `X` be a finitely generated admissible `(𝔤_ℂ, K)`-module in inner type
and `P` a minimal parabolic pair with complex nilradical `𝔫`. Then
`X.jacquetModule P` is stable under the transposed Lie algebra operators.
Its Lie-stable subspaces satisfy both chain conditions.

The proof applies `jacquetModuleFiniteLengthReduction`, which implements the
weight argument of Wallach, *Real Reductive Groups I* (1988), Lemmas 4.1.3
and 4.1.4, printed pp. 109–111. The reduction proves stability directly.
For the chain conditions it uses the finite dimension of `X / 𝔫X`, supplied
for nonzero `X` by the first conclusion of `casselmanNilradicalQuotient`
and automatic for zero `X`.

The four remaining inputs control the weights that can occur in the
highest weight argument. `splitCartanOfReductive` supplies split Cartan
subalgebras. By `harishChandraIsomorphism`, a central character determines
the values of the invariant polynomials at the shifted weight.
`invariantEvaluation` separates the orbits of the finite reflection group
(`rootReflectionGroupFinite`), so each such character allows only finitely
many weights. The reduction combines this with finiteness of the possible
central characters to obtain both chain conditions.
