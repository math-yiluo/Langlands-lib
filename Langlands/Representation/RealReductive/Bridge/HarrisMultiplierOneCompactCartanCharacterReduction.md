# Harish-Chandra's compact Cartan character formula on the multiplier-one Harris group from one character function

The module `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterReduction`
states Harish-Chandra's character formula on the multiplier-one group `H = ker ν` in its
existence form, `HarrisMultiplierOneCompactCartanCharacterExistenceStatement`. It proves that
this form implies `Langlands.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement`
(module `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement`).
The implication is `HarrisMultiplierOneCompactCartanCharacterReductionStatement`, and
`harrisMultiplierOneCompactCartanCharacterReduction` proves it. The module does not prove
the existence statement.

## The existence statement

Harish-Chandra's Theorem 16 (*Discrete series for semisimple Lie groups II*, Acta Math. 116
(1966), §41, p. 96; Knapp, *Representation Theory of Semisimple Groups*, 1986, Theorem 12.7,
p. 436) is about a discrete series. It gives a regular parameter `λ`, and the representation
has the infinitesimal character of `λ`. Its character is a function on the regular set, and
on the regular elements of a compact Cartan subgroup this function is the quotient of an
alternating sum of torus characters by the Weyl denominator. The existence statement is this
form of the theorem, for the irreducible summands of the restriction of a Harris discrete
series to `H`.

The data are those of the target statement:

- a character `χ` of the centre of `G = D.rationalInvolution.Points ℝ`;
- a Haar measure `μ` on the norm-one group `G₁ = normOne σ`;
- a `RealRepresentation D C` `P` that is a discrete series for `μ` and has central character
  `χ⁻¹`;
- an irreducible `(𝔤, K)`-submodule `S` of the compact-finite vectors of `P`
  (`IsIrreducibleGKModule`).

`R₀ = harrisSummandAction P _ hχ S hK hL` is the action of `H` on the Hilbert closure of `S`.
The statement asserts that there is `lam : I → Fin n → ℝ` with three properties.

1. In every block `τ`, `lam τ` has distinct entries. Each entry differs from
   `ρ_c = (n - 1)/2 - c` by an integer.
2. In every block `τ`, the Gelfand central elements `VermaCentral.gel n k` act on `S` by
   `VermaShifted.character n (lam τ + ρ)`. They act through `harrisUnitaryBlockEnvelopingInclusion τ`
   and the complexified Lie action. This is the lower Verma central character of the weight
   `lam τ + ρ`, that is, the infinitesimal character of the parameter `lam τ`. In Lean the
   weight is written `lam τ c - c + (n - 1)/2`.
3. Some function `Ψ : H → ℂ` with `IsMultiplierOneRegularCharacter D C R₀ μ χ Ψ` satisfies the
   formula below. Take `g ∈ H` whose matrices `pointMatrices D C g τ` are diagonal, with
   entries `d τ` distinct in every block. Then `Ψ(g)` is
   `(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{w lam - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))`.

The formula uses the notation of the target statement:

- `δ` is `harrisPositiveHalfSum lam`.
- The denominator is `harrisPositiveRootProduct lam`.
- `ξ` is `harrisTorusCharacter`.
- `W_K` is `harrisSignatureWeylSubgroup C.distinguished _`, acting by `(w lam)_c = lam_{w⁻¹ c}`.
- `det(w)` is `harrisWeylSign`.

The target statement differs from the existence statement in two ways:

- It asserts the formula for every regular character function of `R₀`, not for one.
- It takes a weight `ν` and the hypothesis that the Gelfand elements act on `S` by
  `VermaShifted.character n (ν τ)`. It then concludes that `lam τ` is a permutation of
  `(ν τ c + c - (n - 1)/2)_c`.

## Proof of the reduction

Three lemmas of the module carry the proof.

`eqOn_of_isMultiplierOneRegularCharacter`: two regular character functions `Θ` and `Ψ` of the
same action `R` of `H` agree on `{g : H | IsRegularSemisimple D C g.val}`, if
`r ↦ χ(scalarCentral σ r)` is continuous on `ℝˣ`.

- By `IsMultiplierOneRegularCharacter`, both functions are continuous on this open set.
  The set is open by `isOpen_isRegularSemisimple`.
- Test functions `f` that vanish off the multiplier-one points have the same trace against
  both. The private lemma `hasTrace_unique` shows that the trace in `ClozelRealPlace.HasTrace`
  is determined: the operator is fixed by its integrated identity, and the trace is its value.
  So `∫ f (Θ - Ψ) = 0` for the comap of `μ` along `harrisMultiplierOneInclusion D`, which is a
  Haar measure by `isHaarMeasure_comap_harrisMultiplierOneInclusion`.
- Suppose `Θ(x) ≠ Ψ(x)` at a regular `x`. Let `L(z) = Re(conj(Θ(x) - Ψ(x)) z)`. By continuity,
  `L(Θ - Ψ) > 0` on a neighbourhood `U` of `x`. Since `harrisMultiplierOneInclusion D` is an
  open embedding, the image of `U` is a neighbourhood of `x` in `G₁`.
- `exists_normOne_smoothBump` gives a nonnegative smooth bump `b` on `G₁` with `b(x) > 0` and
  support inside that image. `TestFunction.ofNormOne` extends it to a test function on `G`,
  using the linear form that takes the real part of the `(0, 0)` entry at the distinguished
  place; this form is `1` at the identity.
- Then `b · L(Θ - Ψ)` is nonnegative and integrable, with zero integral. It is also continuous
  and positive at `x`. A Haar measure gives positive mass to the open set where it is nonzero,
  so the integral is positive, a contradiction.

`isRegularSemisimple_of_pointMatrices_eq_diagonal`: a point whose matrices are diagonal with
distinct entries is regular semisimple. The characteristic polynomial of the diagonal matrix
is `∏_c (X - d_c)` (`Matrix.charpoly_diagonal`), and its roots are the entries
(`Polynomial.roots_multiset_prod_X_sub_C`), which have no repetitions.

`exists_perm_of_gel_action_eq`: suppose the Gelfand elements act on a nonzero module by the
lower Verma central characters of two weights `x` and `y`. Then the two scalars agree for
every `k`. Unfolding `VermaShifted.character` with `VermaCentral.gam_gel`, they are the
Gelfand polynomials at `x + (0, …, n - 1)` and `y + (0, …, n - 1)`. So
`GelfandSeparation.exists_perm_of_gel_eq` gives a permutation `s` with
`x_a + a = y_{s(a)} + s(a)`.

`harrisMultiplierOneCompactCartanCharacterReduction` assembles these:

1. Apply the existence statement to the data to get `lam` with properties 1–3.
2. `S` is nonzero, since an irreducible `(𝔤, K)`-module is nontrivial (`IsIrreducibleGKModule`).
3. `RealRepresentation.continuous_of_hasCentralCharacter` shows that `χ⁻¹` is continuous, and
   therefore so is `r ↦ χ(scalarCentral σ r)`.
4. Apply `exists_perm_of_gel_action_eq` to the weights `ν τ` and `lam τ + ρ`. The resulting
   permutation gives `lam τ (s c) = ν τ c + c - (n - 1)/2`.
5. For a regular character function `Ψ` and a diagonal point `g` with distinct entries, `g` is
   regular semisimple. `eqOn_of_isMultiplierOneRegularCharacter` then identifies `Ψ(g)` with
   the value of the character function supplied by property 3, which is given by the formula.
