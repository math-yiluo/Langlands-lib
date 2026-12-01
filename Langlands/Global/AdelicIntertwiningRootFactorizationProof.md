# Root factorization of continued intertwining operators

`Langlands.Global.intertwiningRootFactorization` proves
`Langlands.Global.IntertwiningRootFactorizationStatement.{u}` with all its hypotheses.
For the given number-field parabolics and inducing form, it gives a finite expansion of the
normalized operator that agrees with the defining operator at every adelic point for all
sufficiently regular parameters. The scalar coefficients are meromorphic in linear coordinates
with a common domain `D`. On `D` each coefficient is a finite sum of products of factors
that are either entire in linear coordinates or meromorphic with domain `D` and invariant
under translations within `D` by the kernel of a source unipotent root form.

## Lean proof

The proof applies `intertwiningRootFactorization_of_inputs` from
`Langlands.Global.AdelicIntertwiningRootFactorizationAssembly` to four theorems.

- `intertwiningMeromorphicContinuation` supplies finite expansions with automorphic
  generators and meromorphic scalar coefficients for the steps and partial composites.
- `intertwiningCocycle` identifies the expansion of a composite with the composition of
  the two expansions on their common domain, using the Weyl parameter in the second operator.
- `intertwiningStandardization` compares the original operator with a finite combination of
  standard operators using entire multipliers. It supplies a compact with Iwasawa coverage
  for the standard family and transports regularity and root kernels to the standard parameters.
- `intertwiningElementaryChain` gives the elementary decomposition, the rank-one kernel
  invariance on the regular region, and the transport of each step's root kernel back to a
  root kernel of the standard source parabolic.

The assembly inducts along the chain using `HasRootFactorizedExpansion.step`. Re-expanding
in a linearly independent family transfers the rank-one invariance to the scalar coefficients,
and the meromorphic identity principle extends that equality to pairs of points in the
coefficient domain. The cocycle gives sums of products of the previous coefficients and the
step coefficients evaluated at the Weyl parameter. Finally
`exists_rootFactorization_of_combination` pulls the expansions back to the original parameter
space, includes the entire multipliers, and uses the finite intersection of the pulled-back
domains as `D`. It chooses common lengths for the sums and products. Agreement with the
original operator holds at a common regularity threshold.

## Sources

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc.
37 (2024), Theorem 2.3 (3) and (5), p. 191, gives finite-dimensional meromorphic continuation
and multiplicativity. Section 8.6, pp. 225–226, uses dependence on the single coroot coordinate
for an elementary symmetry and the decomposition and multiplication of these operators.
See Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.1.8(c),
pp. 14–15, for the elementary decomposition and II.1.6, pp. 87–90, for the intertwining
operators and their multiplication.
