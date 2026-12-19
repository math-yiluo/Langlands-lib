# Jordan components of a rational point: proof

`Langlands.GroupScheme.jordanComponents` proves
`Langlands.GroupScheme.JordanComponentsStatement.{u}`. Let `G` be a connected
reductive group over an algebraically closed field `K` of characteristic zero
and `g ∈ G(K)`. Then `g = s u` with commuting `s, u ∈ G(K)`. The point `s`
lies in the image of a torus. For every smooth closed subgroup `j : H ⟶ G`
with `g ∈ H(K)`, we have `s ∈ H(K)` and `u ∈ H⁰(K)`.

The module also proves `JordanComponents.exists_expPoly_point`. Let
`ζ : MatrixRepresentation Z n` be a closed embedding of an affine group `Z`,
let `x ∈ Z(K)`, and let `Φ` be an invertible matrix of exponential polynomials
(`ExpPolyAlgebra K`) whose diagonal values `Φ(k, k)` are `ζ(x)^k`. Then `Φ` is
the matrix of a point of `Z` with values in `ExpPolyAlgebra K`.

## Route

The Lean proof does not follow Milne's intrinsic construction of `g_s` and
`g_u` through the regular representation. It interpolates the powers of `g`
inside one faithful matrix representation.

1. `affineLinearEmbeddingStatement` gives a closed embedding
   `ρ : G ⟶ GL_N`. `exists_expPoly_matrix`
   (`Langlands.GroupScheme.JordanComponents.SpectralPoint`) splits
   `ρ(g) = S U` into commuting semisimple and unipotent parts. It also gives an
   invertible matrix `Φ` of exponential polynomials with
   `Φ(a, n) = S^a U^n`. Then `Φ(k, k) = (S U)^k = ρ(g^k)`.
2. The diagonal evaluations `expEval K k k` detect zero
   (`eq_zero_of_expEval_diag`), and each `Φ(k, k)` is the matrix of the
   rational point `g^k`. So `exists_affinePoint_of_specializations`
   (`Langlands.GroupScheme.JordanComponents.ClosedLift`) gives a point `y_G` of
   `G` with values in `ExpPolyAlgebra K` and `ρ(y_G) = Φ`. This is
   `exists_expPoly_point`.
3. Take `s` to be the specialization of `y_G` at `(1, 0)` and `u` its
   specialization at `(0, 1)`. Their `ρ`-matrices are `S` and `U`. Since
   `ρ(K)` is injective (`MatrixRepresentation.rationalMatrix_injective`), the
   identities `S U = ρ(g)` and `S U = U S` give `s u = g` and `s u = u s`.
4. Torus. The specialization of `y_G` at `(a, 0)` is `s^a`, as their
   `ρ`-matrices agree. Take any representation `ρ'` of `G`. Then `ρ'(y_G)` is a
   matrix of exponential polynomials whose value at `(a, 0)` is `ρ'(s)^a`. So
   `isSemisimple_of_expEval_pow` shows that `ρ'(s)` is semisimple. Then
   `semisimplePointMaximalTorus` (Milne, Corollary 17.36) puts `s` in a
   maximal torus, and the torus clause follows.
5. Subgroups. Let `g = j(g_H)`. The restriction `ρ ∘ j` is a closed embedding
   (`isClosedSubgroup_restrict`) with `(ρ ∘ j)(g_H) = ρ(g)`. Step 2 for `H`
   gives a point `y_H` of `H` with matrix `Φ`. Its specializations at
   `(1, 0)` and `(0, 1)` are points of `H(K)` whose images in `G(K)` have
   matrices `S` and `U`. By injectivity these images are `s` and `u`, so
   `s ∈ H(K)`.
6. Identity component. Let `u_H ∈ H(K)` be the specialization of `y_H` at
   `(0, 1)`. `IdentityComponent.positivePowerExponent` gives `e > 0`, and
   `IdentityComponent.positivePowerPoint` gives a point `p ∈ H⁰(K)` with
   image `u_H^e`. `exists_polynomial_unipotent_family` gives an invertible
   polynomial matrix `Ψ` with `Ψ(k) = U^(e k)` and `Ψ(1/e) = U`. Evaluations
   at natural numbers detect zero in `K[X]` in characteristic zero
   (`UnipotentMatrix.polynomial_eq_zero_of_eval_natCast`). Also `Ψ(k)` is the
   matrix of `p^k` under the closed embedding `ρ ∘ j ∘ ι` of `H⁰`. So
   `exists_affinePoint_of_specializations` gives a `K[X]`-point of `H⁰` with
   matrix `Ψ`. Its specialization at `1/e` is a point of `H⁰(K)`. Its image in
   `G(K)` has matrix `U`, so by injectivity it is `u`.

## Hypotheses used

From `IsConnectedReductive G`, only smoothness, affineness and connectedness
of `G` are used. The torus step needs these for
`semisimplePointMaximalTorus`. The trivial-unipotent-radical condition is not
used. Characteristic zero is used for the independence of exponential
polynomials and for polynomial interpolation at natural numbers. Algebraic
closure is used for the spectral idempotents of `S` and in
`semisimplePointMaximalTorus`.

## Source

The statement combines J. S. Milne, *Algebraic Groups* (2017), source
`milne-2017-algebraic-groups`, Theorem 9.18 (Jordan decomposition), 9.21
(functoriality), Corollary 17.36 (semisimple elements lie in tori) and 14.30
(unipotent elements in characteristic zero), as recorded in
`Langlands/GroupScheme/JordanComponentsStatement.md`. Only Corollary 17.36
enters the Lean proof, through `semisimplePointMaximalTorus`. The other parts
are proved by the interpolation argument above.
