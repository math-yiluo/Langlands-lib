# Inflation of continuous χ-data and ζ-data

`ReductionInflationStatement` addresses Corollary 5.3.3(4), Corollary
5.3.4 and Definition 5.3.5 in T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. **148** (2026),
pp. 1264–1265 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
It uses the product formula for the norm from `Levi.ReductionNorms`.

For the signed reduction $π$ put $b=πa$. The function `π.inflate χ` at
$a$ sends $x$ to $χ_b(N_{F_a/F_b}x)$ on the units of $F_a$. The family
laws, continuity and ζ-data conditions are transported separately. For a
symmetric $a$ the index $b$ is symmetric, and the norm on pair fields is
the restriction of this same norm. `D.IsQuadraticReduction E π` says that
a pair-field unit is a quadratic norm at $a$ exactly when its image is a
quadratic norm at $b$. This condition transports the χ-data restriction.
When $a$ is asymmetric there is no quadratic or triviality test at $a$,
even if $b$ is symmetric. No relation on character labels is needed.

The final clauses give the reciprocity calculation. `IsStabilizerNorm`
identifies the Artin value of a Weil element in the smaller stabilizer,
viewed in the larger one, with the norm of its original Artin value.
Assume the Weil projection is surjective, both `IsArtinFamily` conditions
hold, and there are χ-data on both sides. To see why these hypotheses
suffice for the quadratic comparison, the norm preserves quadratic norms
by equivariance. A lift $v$ of a flip at $a$ also flips $b$. The transfer
condition gives a nonnorm $y$ from $v^2$ at $a$ whose image at $b$ is a
nonnorm too. For every nonnorm $x$ at $a$, the product $xy$ is a norm by
multiplicativity of the quadratic restriction. Applying the same restriction
at $b$ shows that the image of $x$ must be a nonnorm. This uses existence
of χ-data only to express the two quadratic tests as characters. In
characteristic zero `CoverDatum.exists_continuous_chi` supplies such data.

The statement allows any characteristic under the listed local inputs.
It also records continuity of the ambient finite product defining the norm,
compatibility with products and quotients of families, and the identity and
composition formulas on the field units. The latter are consequences of
the tower law. No equality of arbitrary extensions away from the field units
is required for these two formulas.
