# Constructing the coordinates

`coordinates` proves `CoordinatesStatement`. Let $R=K[[t]]$, $F=K((t))$
and $d=[L:F]$ with $d$ nonzero in $K$.

## The root and the field map

The pinned `WeilConjectures.FieldTheory.TameLaurentSeries` proves
`PowerSeries.exists_pow_finrank_eq_X_and_adjoin_eq_top`. Its proof uses
Hensel lifting to extract a root of the unit in a uniformizer decomposition
and Eisenstein irreducibility for $Z^d-t$. The theorem uses a common
universe for $K$ and the extension field. `exists_root` embeds $L$ in an
algebraic closure of $F$ and applies the theorem to the image field. Its
degree is $d$ by the linear equivalence. Transport the root back and use
`PowerSeries.finrank_adjoin_of_pow_eq_X` to recover generation in $L$.

Expansion sends $t$ to $X^d$. It is injective by reading the coefficients
at multiples of $d$, so `IsFractionRing.lift` gives a homomorphism from
$F$ to $K((X))$. In this target algebra $X$ is a root of the image of
$Z^d-t$. The polynomial is the minimal polynomial of the chosen root $u$ in
$L$ by `PowerSeries.irreducible_X_pow_sub_C_X_of_ne_zero`. The power
basis of the simple extension therefore lifts the base homomorphism to a
field homomorphism $f$ sending $u$ to $X$.

## The integral image and the basis

`coeff_expand_sum` computes coefficient $dm+i$ of
$\sum_{j<d} a_j(X^d)X^j$ as coefficient $m$ of $a_i$. The other terms
vanish by reducing exponents modulo $d$. `exists_expand_sum` reverses
this calculation using quotient and remainder. These formulas prove
uniqueness and existence of the expansion without any topology.

Since $u^d=t$, the root and its powers are integral. By the expansion,
every power series lies in the image of the $R$-span of these powers.
Conversely, `IsIntegral.map_of_comp_eq` transports an integral relation
along the expansion square. Integral closedness of $K[[X]]$ then puts the
image of every integral element in $K[[X]]$. This proves spanning by
injectivity of $f$, and the coefficient calculation proves linear
independence. Pulling back the image along the inclusion of power series
in Laurent series gives the integral ring equivalence. Surjectivity on
fractions follows by lifting a numerator and a denominator separately.

`Coordinates.integerEquiv_base`, `Coordinates.integerEquiv_C` and
`Coordinates.integerEquiv_u` give the resulting integral identities by
injectivity into the fraction field. `Coordinates.integral_u` supplies
the integral element used in the last identity.
