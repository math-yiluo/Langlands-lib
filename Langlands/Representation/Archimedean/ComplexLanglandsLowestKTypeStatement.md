# The lowest `U(n)`-type of a Langlands quotient of `GL_n(ℂ)`

`Langlands/Representation/Archimedean/ComplexLanglandsLowestKTypeStatement.lean` defines the
complexified compact action `complexCompactAction` and states
`Langlands.Archimedean.ComplexLanglandsLowestKTypeStatement`. The file states the result and does
not prove it.

## Definitions

`complexCompactAction π Z`, for a `(𝔤𝔩_n(ℂ), U(n))`-module `(ρ, π)` with
`π : ℂ ⊗_ℝ 𝔤𝔩_n(ℂ) → End(V)` and `Z ∈ 𝔤𝔩_n(ℂ)`, is `π(1 ⊗ X + i ⊗ Y)`, where
`X = (Z - Zᴴ)/2` and `Y = (Z + Zᴴ)/(2i)`. Both `X` and `Y` are skew-Hermitian and `Z = X + iY`.

This is the action of `𝔨_ℂ = 𝔲(n) ⊗_ℝ ℂ ≅ 𝔤𝔩_n(ℂ)` obtained from the inclusion of
`𝔨₀ = 𝔲(n)` in `𝔤₀ = 𝔤𝔩_n(ℂ)` by extending ℂ-linearly. For skew-Hermitian `X`,
`complexCompactAction π X = π(1 ⊗ X)`. By `IsComplexGKModule`, this is the derivative of the
action `ρ` of `U(n)`.

Highest weight vectors are those of `GLPRV.IsHighestWeightVector`
(`GLTensorPRVStatement`). A vector `v` is a highest weight vector of weight `μ` when:
- `v ≠ 0`;
- `complexCompactAction π E_pq v = 0` for `p < q`;
- `complexCompactAction π E_pp v = μ_p v`.

Here `E_pq = Matrix.single p q 1`.

## Statement

Let `(ρ, π)` be a `(𝔤𝔩_n(ℂ), U(n))`-module (`IsComplexGKModule`) that is irreducible
(`IsIrreducibleGKModule`). Let `d : Fin n → ComplexCharacterData` be characters
`d_i : z ↦ (z/|z|)^{l_i} |z|^{2 t_i}`, with `l_i = (d i).weight` and `t_i = (d i).exponent`.
Suppose `List.ofFn d` is in the Langlands order (`IsComplexLanglandsOrdered`), that is
`Re t_0 ≥ ⋯ ≥ Re t_{n-1}`.

Let `A` be a nonzero intertwining map (`IsComplexStandardIntertwining`) from the
`U(n)`-finite functions of `complexStandardModule n (List.ofFn d)` to `V`. Let `τ` be a
permutation such that `p ↦ l_{τ p}` is decreasing, so that `η = (l_{τ 0}, …, l_{τ (n-1)})` is
the decreasing rearrangement of `l`. Then `V` contains a highest weight vector of weight `η`
for `complexCompactAction π`.

Since `V` is irreducible, `A` is surjective and `V` is an irreducible quotient of the standard
module, i.e. a Langlands quotient.

## Normalization

The functions of `complexStandardModule n ds` satisfy
`f(diag(a) u g) = Π_i χ_i(a_i) |a_i|^{…} f(g)`, where `χ_i = complexPositionCharacter ds i` is
the character of the `i`-th entry of `ds` (`principalSeries`).

On the diagonal unitary torus `T`, this reads `f(t k) = t^l f(k)` with
`t^l = Π_i t_i^{l_i}`. By Frobenius reciprocity, the restriction to `U(n)` identifies the
`U(n)`-finite functions with the representation of `U(n)` induced from the character `t^l` of
`T`. Hence an irreducible representation `V_μ` of `U(n)` occurs with multiplicity equal to the
dimension of the weight space of weight `l` in `V_μ`.

Every such `μ` is `η` plus a sum of positive roots. `η` itself is the unique one of smallest
norm `‖μ + 2ρ‖`; it is the lowest `U(n)`-type in the sense of Vogan, and occurs with
multiplicity one.

The weights here are computed for the derivative of right translation, with the conventions of
`complexCompactAction`. Two cases illustrate them:
- For `n = 1`, the function `k ↦ k^l` on `U(1)` has weight `l`.
- For `n = 2` and `l = (0, 1)`, the functions `k ↦ k_{2j}` span the standard representation of
  `U(2)`, of highest weight `η = (1, 0)`.

## Provenance and role

D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*, Invent. Math. 83 (1986),
449–505:
- Theorem 4.9 (p. 459): for `G = GL(n, F)`, every irreducible `(𝔤, K)`-module has a unique lowest
  `K`-type, which occurs with multiplicity one.
- Theorem 6.4 (p. 464): every irreducible `(𝔤, K)`-module `X` is the unique irreducible quotient
  of a standard module `C(X)` whose lowest `K`-types are the same as those of `X`.

For `GL_n(ℂ)` the standard module of a Langlands quotient is the principal series of
Langlands-ordered characters. Its tempered part is irreducible (the Library's
`ComplexTemperedStandardIrreducibleStatement`). Hence the lowest `U(n)`-type `η` described above
is the lowest `U(n)`-type of every irreducible quotient. The Langlands classification is
A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
Princeton University Press, 1995, Theorem 11.198 (p. 741).

The statement is an input for the uniqueness part of
`Langlands.RealReductive.ComplexRegularUnitaryStatement`. Parthasarathy's Dirac inequality is
applied to the `U(n)`-type `η` of a unitary Langlands quotient
(`Langlands.RealReductive.Dirac.DiracInequalityStatement`,
`Langlands.RealReductive.Dirac.DiracWeightInequalityStatement`).
