# The Langlands parameters of irreducible archimedean products

`productParameter` proves `ProductParameterStatement` over ℝ and ℂ.
When the normalized product of real determinant twists of irreducible
admissible factors is presented as an irreducible admissible block, its
Langlands parameter is the multiset union of the twisted parameters.

Tadić (2009), Proposition 1.2, describes how a determinant twist shifts
the parameter. Propositions 3.4 over ℂ and 4.6 over ℝ show that the
Langlands quotient for the union of two parameters occurs as a subquotient
of the product of the corresponding irreducibles. For a finite product,
exactness and induction in stages let this comparison be iterated.
[GL(n, ℂ)^ and GL(n, ℝ)^](https://www.math.utah.edu/~ptrapa/math-library/tadic/Tadic_GLn_Arch.pdf#page=7)

Mœglin–Waldspurger (1989), §I.2 (5), p. 609, motivates the result through
the normalizing-factor identity for a representation with given Langlands
data.
[Le spectre résiduel de GL(n)](https://www.numdam.org/item/10.24033/asens.1595.pdf#page=6)

The proof applies `productParameter_of_induction` with
`blockInductionStagesAtZero`, `blockInductionSubquotient`,
`complexStandardFiniteLength`, and `complexLanglandsConstituentDominance`.

Replace each irreducible coefficient by the standard module of its
Langlands parameter. Induction in stages identifies the resulting
induction with the standard module of the twisted union. Permuting
inducing blocks preserves irreducible constituents, so this induction
contains the irreducible quotient of the ordered union.

Successive surjections replace the standard coefficients by the
irreducible coefficients. If the irreducible quotient of the ordered
union were lost in one step, exactness and finite length would give a
simple subquotient of the corresponding kernel. Inducing a standard
module surjecting onto that simple subquotient in the chosen coordinate
recovers the constituent. The constituent also pulls back along the
surjections in the previously replaced coordinates.

The standard module of the simple subquotient has a strictly smaller
shifted sum of squared real exponents because the kernel is proper. In
the real case the sum repeats each exponent according to the rank of
its block. Additivity gives a strictly smaller squared sum for the new
union. Weak dominance for the constituent in the new union gives the
reverse inequality.

The quotient of the ordered union therefore occurs in the irreducible
product. Its quotient map transfers to the product along the resulting
isomorphism. The theorems `realLanglandsQuotientUnique` and
`complexLanglandsQuotientUnique` identify every parameter of the product
with the union up to permutation.
