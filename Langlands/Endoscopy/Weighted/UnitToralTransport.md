# Integral diagonalization along a toral direction of unit discriminant

Work over a nonarchimedean local field $F$. Let $M$ be an integral model
of $G$ and $\chi$ an integral cocharacter. `RationalLie.UnitToralDirection`
requires that the generic and special fibers be connected reductive, that
the generic centralizer of $\chi$ equal the scheme centralizer of a Lie
vector $z$, that this centralizer be represented by a maximal torus, and
that the square root of the normalized absolute value of the Lie
discriminant of $z$ be one.

`UnitToralDirection.exists_integral_diagonalizer` takes an integral Lie
vector $y$ with $g\cdot y=z$ for $g\in G(F)$ and produces an integral
point with the same property. This is a consequence of the unit radical
calculation in `UnitRadical` and the Iwasawa factorization in
`LeviIwasawaProof`.

Indeed $z$ belongs to the Lie algebra of its own centralizer. The equality
of centralizers therefore lifts $z$ to a vector $x$ of the cocharacter Levi.
The image of every Levi tangent vector belongs to the tangent centralizer
of $z$. In finite coordinates the adjoint differential identifies this
condition with vanishing of the bracket with $z$. Injectivity of the Levi
differential gives $\operatorname{ad}(x)=0$ in the Levi. The determinant
modulo its kernel is one, so the normalized discriminant ratio is one.

Write $g=l t k$ with Levi factor $l$, radical factor $t$, and integral $k$.
The vector $g^{-1}\cdot z=y$ is integral, so `ToralCell.integral_of_factor`
puts $t$ in the integral subgroup. Since $l$ centralizes $z$, the product
$tk$ still takes $y$ to $z$. This proves `ToralCell.exists_integral_diagonalizer`
for the lift $x$ and yields the assertion for $z$.
