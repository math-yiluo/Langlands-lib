# The uniform fixed-vector bound for a single split-algebra gamma factor

The theorem `splitSimpleAlgebraGammaLevel` proves
`SplitSimpleAlgebraGammaLevelStatement`. Let \(n\) be the matrix rank and
\(c=n\,a(\psi)\), where `additiveConductor` is zero for a character of
integer-ring conductor and gives the valuation of its scaling parameter for
a general character. Every gamma factor in the statement has order at
least \(c\). For an integer \(N\), the common subgroup is the inverse image
of the level \(\max(1,(N-c).{\rm toNat})\) principal congruence subgroup
under the isomorphism \(B^\times\simeq{\rm GL}_n(F)\).

The isomorphism carries the representation and its bi-smooth coefficients
to the matrix group. The chosen coefficient is nonzero on a unit, since it
vanishes off the units. The proof embeds the representation in a normalized
product of irreducible supercuspidal blocks, as in Bernstein–Zelevinsky,
*Induced representations of reductive \(p\)-adic groups I* (1977), §4.1,
printed p. 454, and Casselman, *Introduction to the theory of admissible
representations of \(p\)-adic reductive groups* (1995), Theorem 5.1.2.
Smooth dual extension along the injection gives inclusion of the bi-smooth
coefficient space into that of the product. The proof uses the matrix
functional equation of this product, assembled from the rank-one and
supercuspidal data by `finiteProductMatrixFunctionalEquation`. The
single-coefficient comparison identifies the order in the statement with the
order of the product's matrix gamma expression for the same character.

The rank-one Godement–Jacquet and Rankin–Selberg comparison and the
Rankin–Selberg product law give a lower bound \(c+\sum_i a_i\), with \(a_i\)
the nonnegative newvector conductor of the \(i\)-th supercuspidal block.
The character shift is the one in Deligne–Kazhdan–Vignéras, *Représentations
des algèbres centrales simples p-adiques* (1984), B.1.e. The rank-one
blocks use Tate's local conductor theorem, as recalled in
Jacquet–Piatetski-Shapiro–Shalika, *Conducteur des représentations du
groupe linéaire* (1981), §1.1, printed p. 199. The higher-rank blocks use
the supercuspidal case of §5.1, printed p. 211.

An order at most \(N\) thus bounds every \(a_i\) by \((N-c).{\rm toNat}\).
The positive principal level gives a nonzero fixed vector in every block.
The lifting argument of Casselman's Proposition 3.3.6, implemented by
normalized Jacquet evaluation and averaging, gives a nonzero fixed vector
in the embedded representation.
