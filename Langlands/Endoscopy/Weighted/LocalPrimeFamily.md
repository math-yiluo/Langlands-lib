# Prime descent from scalar comparisons of local Lie families

For a local Lie family $U$ and a regular parameter $b$, let $m(U,b)$ be
the product of the periods of the chosen stabilizer tori of all rational
classes. The product is finite and positive. Every class period divides
it, including when a period equals one.

## One stable orbit

A `ScalarComparison` over a finite unramified field $K$ consists of the
Levi extension and torus alignment, the isomorphism of integral ambient
models, and an equivalence on rational classes. For each corresponding
pair of representatives it requires a rational conjugacy in the upper
Levi. It does not require a comparison of the integrals.

`LocalLieFamily.primeFamily` takes such comparisons at all indices.
Assume standard measures throughout and equality of corresponding
coefficients at sufficiently large prime indices. Suppose the degrees
at these primes are $\ell^{2\varphi(m)}$ for a positive multiple $m$ of
$m(U,b)$. The degrees are then one modulo each class period for large
primes. Levi conjugacy gives ambient conjugacy, so `discriminant_order`
applies by preservation of the base field order. With the same conjugacy,
`cosetComparison` applies to the normalized cosets, using the Frobenius
generator of $K/F$ and the inclusion in the inertia fixed field. We use
the translation parameters of each base stabilizer and the common
finitely generated module of weights of $U$. This gives every field of
`LieSumData.PrimeFamily`.

## The full equation

A `ScalarLift` carries upper local data and parameter, standard measures,
the comparisons for the ordinary term and all induced rows, and the
ordinary character identity. The induced coefficients are identically
one. Suppose such lifts exist in all degrees congruent to one modulo
some fixed $t>0$, with the upper equation whenever the upper residue
cardinality exceeds a fixed bound. Then `equation_of_scalar_lifts`
proves the base equation for standard measures.

Indeed take $m$ to be $t$ times the ordinary translation period times
the product of the induced translation periods. Choose the fields
`UnramifiedStage.atIndex` for $m$. Their degrees are one modulo $t$
even at exceptional indices, so we can choose the lifts everywhere.
Their eventual degree and residue formulas and the preceding construction
give `PrimeExtensions`. Its descent theorem uses the equations at the
large prime indices to conclude. This deduction leaves the construction
of the lifts and the large residue field identity as hypotheses.
