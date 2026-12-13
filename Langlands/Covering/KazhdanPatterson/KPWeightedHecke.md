# Separating finite sets with uniformly controlled Hecke traces

`WeightedTrace.localTests` fixes an irreducible admissible target $σ$ and
a family of irreducible admissible representations $π_i$ preserving inner
products. For every finite list of indices it gives a test with the same
nonzero target trace, zero trace on each inequivalent representation in the
list, and absolute trace on every $π_i$ bounded by three times the absolute
trace of a single reference test.

Choose a compact open subgroup $K$ fixing a nonzero vector of $σ$.
The reference test is the unit of its Hecke corner, whose trace is the
dimension of the fixed vectors. Use the density argument of
[ProductTraceMultiplicityOne](../../Representation/Character/ProductTraceMultiplicityOne.md)
on the corner modules. For two inequivalent simple modules the projection
onto the first factor of their direct sum commutes with every module
endomorphism, since the off-diagonal homomorphisms vanish. Density on a
finite basis realizes this projection by a corner element. Multiplying such
elements gives $u$ acting by one on the target and zero on all inequivalent
fixed-vector modules in the list. A zero module imposes no condition.
An equivalence of nonzero corner modules would identify the annihilators of
corresponding nonzero vectors, giving equivalent group representations by
`nonempty_equiv_of_cornerAction_eq_zero_iff`.

The elementary [trace bound](KPWeightedCornerBound.md) applies to $r=1-u$.
To construct a common adjoint, compare the action on a fixed vector with
that on the smooth part by the integrated action paired with each inner
product functional. For a double coset $KgK$ the adjoint is the inverse
coset operator times $μ(KgK)/μ(Kg^{-1}K)$ by the fixed-vector pairing in
[UnitaryCornerCharacter](../../Representation/Hecke/UnitaryCornerCharacter.md).
Extend this by conjugate linearity along the span of the double cosets.
The adjoint test has finite $L^1$ norm, giving a common operator bound by
`norm_cornerAction_smoothPart_le`. The normalized separator therefore has
the desired estimates, and `distribution_corner` gives the asserted tests.
