# Testing two character functionals simultaneously

For a representation $\rho$ of $G$, a subgroup $U$ and a character $\chi$,
`TestsCharacter ρ U χ A` means that the subspace $A$ is stable under $U$
and that every $(U,\chi)$-equivariant functional vanishing on $A$ is zero.
If the character functionals are spanned by $L$, one vector of $A$ where $L$
is nonzero suffices to verify the detection condition.

`TestsCharacter.compare` concerns two smooth complex representations $V,W$
of a topological group, with test spaces $A,B$ and equivariant functionals
$L,M$ for the same character. Assume $\chi$ has open kernel and $U$ has an
increasing exhaustion by compact open subgroups. Let $R(v,w)$ be a relation
closed under addition, scalar multiplication and simultaneous translation
by $U$. If $M(w)=L(v)$ for related pairs in $A\times B$, the equality holds
for all related pairs.

This is an algebraic tool for comparing Jacquet evaluations in different
orders of the inducing blocks, as in AGIKMS v3, §§2.1–2.2. It permits the
application of integration in stages to test sections. Verification of the
test spaces and the translation property depends on the models.

## Proof

The detection property passes to the product representation by restricting a
functional to each summand. For any test space, its sum with the space of
character relations is the entire representation. Otherwise a nonzero linear
form annihilating that sum would be equivariant and would vanish on the test
space.

Given a related pair, the relation defines a stable submodule of $V\times W$
containing the pair. It contains zero by scalar multiplication. Apply
`Jacquet.Localization.eventually_characterAverage_mem` in the product
representation to move the pair into $A\times B$. This one twisted average
preserves the relation and fixes the values of $L$ and $M$ on the respective
coordinates. Equality on the test spaces therefore gives equality on the
original pair.
