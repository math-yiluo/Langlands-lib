# Reduction on the integral closure of the constants

`Langlands.Ngo.unramifiedConstants` proves `UnramifiedConstantsStatement`.
Let $R$ be the integers of the inertia fixed field inside a separable
closure of $F$, and let $L$ be the residue field of $R$. The given finite
field $k$ maps to $R$ through the integers of $F$ and to $L$ by reduction.
The construction takes place in $R$ before completion.

## The residue field

`fixedFieldResidueIsAlgClosure` gives algebraic closedness of $L$ using
the residue field of $F$ as base. To prove algebraicity over the specified
$k$, let $q$ be the cardinality of the residue field of $F$.
By `exists_residue_pow_eq_one`, each nonzero $x\in L$ satisfies
$x^{q^d-1}=1$ for some positive $d$. The exponent is positive by
`teichOrder_ne_zero`. This proves finite order for every unit and
integrality over $k$ for every nonzero element. Zero is integral as well,
so $L$ is an algebraic closure of $k$.

## The section

Restrict reduction to the integral closure $S$ of $k$ in $R$. Every
nonzero element of $S$ is integral over a field and hence a unit in
$S$, so the restriction is injective. For $x\in L$, the minimal
polynomial of $x$ over $k$ is separable because $k$ is finite.
At $x$ it vanishes and its derivative is nonzero. Mapping the coefficients
into $R$ and then reducing preserves both evaluations.
By `fixedFieldIntegersIsHenselian`, this simple root lifts to $R$.
The same monic polynomial puts the lift in $S$, proving surjectivity.
The section is the inverse of the resulting isomorphism $S\simeq L$
followed by inclusion in $R$. Evaluating the isomorphism on the image
of $k$ shows that the section respects the given constants.

This supplies a way to lift central representatives in the calculation
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition
3.9.7, p. 53. The proposition compares the images of the components of
the centre and of the special fibre. The coefficient field argument here
is an internal step for working with such representatives over $R$.
