# The difference identity for intertwining operators

`Langlands.Global.intertwiningConstantTermDifference` proves
`IntertwiningConstantTermDifferenceStatement` at an arbitrary universe level. In the setting of that
statement there are a point `t ∈ G(𝔸)`, a complex polynomial `f` and finitely many functions
`root j` of the spectral parameter `λ`, each differentiable in every linear coordinate system, such
that at some parameter no `root j` is a root of `f`, and such that for some `R₀` and every
`R₀`-regular `λ`:

- `f`, evaluated at the left translation by `t`, annihilates the intertwining operator
  `hK.intertwiningOperator hK' iU l iV c π' w φ λ`, the Library form of `M(w, λ)φ`;
- `∏_j (X - root j λ)`, evaluated at the left translation by `t`, annihilates the difference
  between the constant term of the Eisenstein series `E(φ, λ)` along the unipotent radical `V` of
  `Q`, multiplied by the height power `m_Q^{-wλ}`, and that operator.

The polynomial `f` does not depend on `λ`.

The proof follows the argument of J. Bernstein and E. Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.5, pp. 224–225, which uses the
constant-term formula (6.17), p. 208, and the spaces `𝒜_{P'}(μ)` of §6.6, (6.14), p. 206. In place
of those spaces the formal proof uses the finite dimensionality of spans of translates of constant
terms under the positive split component (`ConstantTermSplitComponentFinitenessStatement`). The
journal PDF is registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`
with SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.

## Proof

The module applies `intertwiningConstantTermDifference_of` (module
`IntertwiningDifference/DifferenceProof`) to three Library results.

- `eisensteinConstantTerm` proves `EisensteinConstantTermStatement`, the Library form of (6.17).
- `constantTermSplitComponentFiniteness_of_parabolicHarishChandraFiniteness` proves
  `ConstantTermSplitComponentFinitenessStatement` from `ParabolicHarishChandraFinitenessStatement`.
  The latter is obtained as follows: `parabolicLeviCenterRestriction` proves
  `ParabolicLeviCenterRestrictionStatement`;
  `arithmeticHarishChandraFiniteness_of_leviCenterRestriction` deduces
  `ArithmeticHarishChandraFinitenessStatement` from it; and
  `parabolicHarishChandraFiniteness_of_arithmetic_and_center` deduces
  `ParabolicHarishChandraFinitenessStatement` from these two.
- `FinitePlaceGroupPoints.parabolicIwasawaStatement` proves
  `FinitePlaceGroupPoints.ParabolicIwasawaStatement`, the existence of local Iwasawa compact
  subgroups at the finite places, which is used to construct an auxiliary maximal compact
  subgroup.

## Outline of the helper modules

The modules in `Langlands/Global/IntertwiningDifference/` first treat the case of standard
parabolic subgroups, a representative normalizing the maximal split torus, and a maximal compact
subgroup `K` with Iwasawa coverage for the minimal standard parabolic `P₀`, that is, `K` compact
with `P₀(𝔸) K = G(𝔸)` (module `StandardCase`). For each summand of the constant-term formula, the
finite dimensionality of the span of translates of the constant term of the inducing function
gives a nonzero polynomial annihilating that constant term under translation by a conjugate of a
torus point `t`. Passing the translation through the intertwining integral and multiplying by the
height power rescales the roots of this polynomial by a nonzero constant times an exponential of
a linear form in `λ`. For the summand of the selected representative this linear form is zero,
and the summand multiplied by the height power is the Library intertwining operator; the product
of the resulting polynomials is `f`. For every other summand the linear form takes a nonzero real
value at one common real parameter (module `WeylSeparation`), so some real multiple of that
parameter is a point where none of the rescaled roots is a root of `f` (modules `Separation` and
`Assembly`). The product of the linear factors of all other summands annihilates the difference.

The module `DifferenceProof` then transfers the result to the data of the statement by a rational
conjugation of the target parabolic, a change of the Weyl representative by a rational point of
the Levi, and a comparison of the given maximal compact subgroup with an auxiliary one that has
the same infinite projection and Iwasawa coverage for the minimal standard parabolic. The
auxiliary compact is obtained from the local Iwasawa compact subgroups at the finite places; the
argument uses no property of its intersections with Levi subgroups.
