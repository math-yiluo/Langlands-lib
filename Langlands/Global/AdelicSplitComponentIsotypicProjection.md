# Isotypic projection along a positive split component

Module `Langlands.Global.AdelicSplitComponentIsotypicProjection`.

Let `𝓕` be a compatible family of standard parabolic subgroups of `G` over a number field `F`,
`Q` one of them, `𝔄_Q` its positive split component (`positiveSplitComponent`), and let `𝔄_Q` act
on functions on `G(𝔸)` by left translation, `(a φ)(g) = φ(a g)`. A function `φ` has *polynomial
orbits of degree at most `n` for the exponent `λ`* along `Q` (`HasPolynomialOrbit`) if for every
`g` the function `a ↦ φ(a g) a^{-λ}` on `𝔄_Q` is a polynomial of degree at most `n` in `log a`.
The module constructs, inside the complex group algebra of `𝔄_Q` acting through `shiftAlgHom`
(module `Langlands.Global.AdelicSplitComponentShifts`), the projection to the part of a fixed
exponent `κ`. This is the decomposition of an `𝔄_Q`-finite function into generalized
eigenfunctions (Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, 1995,
I.3.1–I.3.2, pp. 40–43; Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023),
(3.2), p. 10). The projector is a polynomial in the translation by one point of `𝔄_Q` that
separates the finitely many exponents, the device of
`StandardParabolicFamily.exists_positiveSplitComponent_parameterPower_ne` (module
`Langlands.Global.AdelicWeakConstantTermComponentExtraction`); the statements here are internal
tools derived from the Library results named below.

## Results

* `shiftAlgHom_of_eq_leftFunctions_self`: the operator of a point `a ∈ 𝔄_Q` is the left
  translation `GroupAction.leftFunctions` by the inverse of its image in `G(𝔸)`.

* `exists_isotypicProjector`: for a parameter `κ` of `Q`, a finite set `s` of parameters of `Q`
  with `κ ∉ s`, and `n`, there is `D` in the group algebra of `𝔄_Q` with `D φ = φ` for every `φ`
  with polynomial orbits of degree at most `n` for `κ`, and `D φ = 0` for every `φ` with polynomial
  orbits of degree at most `n` for some `μ ∈ s`.

* `exists_isotypicComponent`: let `φ` be automorphic on `U_Q(𝔸) M_Q(F) \ G(𝔸)`
  (`IsAutomorphicOn`), and suppose that for every standard `S ⊆ Q` the constant term is
  `φ_S = ∑_{j < k_S} f_{S,j}` with `f_{S,j}` of polynomial orbits of degree at most `n` for an
  exponent `λ_{S,j}` along `S`. Then for every parameter `κ` of `Q` there is `D` in the group
  algebra of `𝔄_Q` such that for all `S ⊆ Q`
  `(D φ)_S = ∑_j [λ_{S,j}|_{𝔞_Q} = κ] f_{S,j}`,
  where the restriction of an exponent of `S` to the split component of `Q` is
  `nestedExponentRestrict`.

* `exists_fin_reindex_filter`: for a predicate `p` on `Fin k` there are `k' ≤ k` and
  `e : Fin k' → Fin k` with values satisfying `p` such that `∑_{j < k'} g(e j) = ∑_{j : p j} g(j)`
  for every family `g` with values in a fixed commutative monoid (`e` enumerates the indices
  satisfying `p`).

* `exists_isotypicFamilies`: under the hypotheses of `exists_isotypicComponent` and
  `φ = ∑_j f_{Q,j}`, for every parameter `κ` of `Q` there are an automorphic function `φ^κ` on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)` and families `k^κ_S ≤ k_S`, `λ^κ_{S,j}`, `f^κ_{S,j}` (`j < k^κ_S`) such
  that for all `S ⊆ Q`: `f^κ_{S,j}` has polynomial orbits of degree at most `n` for `λ^κ_{S,j}`;
  `φ^κ_S = ∑_{j < k^κ_S} f^κ_{S,j}`; every `λ^κ_{S,j}` is some `λ_{S,j₀}` with
  `λ_{S,j₀}|_{𝔞_Q} = κ`; and `φ^κ = φ^κ_Q = ∑_j [λ_{Q,j}|_{𝔞_Q} = κ] f_{Q,j}`. So `φ^κ` satisfies
  the same kind of hypotheses as `φ`, with only the exponents restricting to `κ`.

## Proofs

`exists_isotypicProjector`. By `exists_positiveSplitComponent_parameterPower_ne` one point
`a ∈ 𝔄_Q` has `a^μ ≠ a^κ` for all `μ ∈ s`. Let `T` be the left translation by `a` and
`z_μ = a^μ`. A function with polynomial orbits of degree at most `n` for `μ` is killed by
`(T − z_μ)^{n+1}` (`isTranslationPolynomialSolution_pow_of_polynomialOrbit` and
`isTranslationPolynomialSolution_iff_aeval`). The polynomials `L = (X − z_κ)^{n+1}` and
`R = ∏_{μ ∈ s} (X − z_μ)^{n+1}` are coprime, so `u L + v R = 1` for some `u`, `v`. Put
`D = (v R)(a)`, so that `D` acts as `(v R)(T)` (`Polynomial.aeval_algHom_apply`). On a function
of exponent `κ`, `(v R)(T) = 1 − u(T) L(T)` is the identity; on a function of exponent `μ ∈ s`
the factor `(T − z_μ)^{n+1}` of `R(T)` is zero.

`exists_isotypicComponent`. The set of standard parabolic subgroups is finite. Let `s` be the
finite set of all restricted labels `λ_{S,j}|_{𝔞_Q}` (`S ⊆ Q`, `j < k_S`) different from `κ`, and
`D` the projector of `exists_isotypicProjector` for `κ`, `s`, `n`. The constant term along `S ⊆ Q`
commutes with the group algebra of `𝔄_Q` on automorphic functions along `Q`
(`constantTerm_shiftAlgHom` with `mem_radicalIntegrableSubmodule_of_automorphicOn`), so
`(D φ)_S = ∑_j D f_{S,j}`. Each `f_{S,j}` has polynomial orbits of degree at most `n` along `Q`
for the restricted exponent (`nestedPolynomialOrbitRestriction`), so `D f_{S,j}` is `f_{S,j}` if
this exponent is `κ` and `0` otherwise.

`exists_isotypicFamilies`. With `D` as above, `φ^κ = D φ`. The identity `D f_{S,j} = f_{S,j}` or
`0` gives `(D φ)_S = ∑_j [λ_{S,j}|_{𝔞_Q} = κ] f_{S,j}` and, applied to `φ = ∑_j f_{Q,j}`, the
formula for `φ^κ` itself. The families are obtained from `exists_fin_reindex_filter` for the
predicate "`λ_{S,j}|_{𝔞_Q} = κ` (if `S ⊆ Q`)" on `Fin k_S`.

## The decomposition

* `exists_isotypicDecomposition`: under the hypotheses of `exists_isotypicFamilies` there is a
  family `φ^κ`, indexed by all parameters `κ` of `Q`, with families `k^κ_S ≤ k_S`, `λ^κ_{S,j}`,
  `f^κ_{S,j}` having the properties of `exists_isotypicFamilies` for every `κ`, such that
  moreover: for every `κ` the constant term of `φ^κ` along `Q` is a finite sum of functions with
  polynomial orbits of degree at most `n` for the single exponent `κ` along `Q`; and
  `φ = ∑_κ φ^κ`, where `κ` runs over the finite set of the restrictions `λ_{Q,j}|_{𝔞_Q}`,
  `j < k_Q`.

  Proof: choose the data of `exists_isotypicFamilies` for every `κ`. The constant term of `φ^κ`
  along `Q` is `∑_j g_j` with `g_j = f_{Q,j}` if `λ_{Q,j}|_{𝔞_Q} = κ` and `g_j = 0` otherwise;
  `f_{Q,j}` has polynomial orbits along `Q` for the restricted exponent
  (`nestedPolynomialOrbitRestriction` for `Q ⊆ Q`). Summing
  `φ^κ = ∑_j [λ_{Q,j}|_{𝔞_Q} = κ] f_{Q,j}` over the restrictions and exchanging the sums gives
  `∑_j f_{Q,j} = φ`.
