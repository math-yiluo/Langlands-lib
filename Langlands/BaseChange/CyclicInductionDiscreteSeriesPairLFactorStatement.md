# The L-factor of a pair of `κ`-lifts of discrete series

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorStatement` states, as
the proposition `CyclicInductionDiscreteSeriesPairLFactorStatement.{u, v, uV, uW, uV', uW'}`,
that for irreducible admissible `κ`-lifts `π` and `π'` of irreducible square-integrable
representations `τ` of `GL_m(E)` and `τ'` of `GL_{m'}(E)`, the Rankin–Selberg L-function of
`π × π'` is the product of those of the pairs `τ × (τ' ∘ σ₀^k)`, `0 ≤ k < d`:

`L(s, π × π') = ∏_{0 ≤ k < d} L(s, τ × (τ' ∘ σ₀^k))`.

This is the L-function identity of Henniart–Herb, 8.1, Theorem (B). The module states the
proposition and does not prove it.

## Notation (Library)

- The setting (`IsCyclicAlgebra σ₀ d`, `κ` with kernel `LocalClassField.normSubgroup F E`,
  the basis `b`, the elements `e₀`, `IsKappaLift`) is that of
  `CyclicInductionDiscreteSeriesTemperedStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement`) and of
  `CyclicInductionKappaLiftSelfPairLFactorStatement` (module
  `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement`); see their pages.
  `IsKappaLift` is defined in `Langlands.BaseChange.KappaLift`.
- `JacquetLanglands.IsSquareIntegrable τ` (module
  `Langlands.JacquetLanglands.EssentiallySquareIntegrable`): admissible, with unitary central
  character and matrix coefficients square-integrable modulo the centre.
- `entrywiseAut (σ₀ ^ k) m'`: the automorphism of `GL_{m'}(E)` applying `σ₀^k` to the entries,
  so `τ'.comp (entrywiseAut (σ₀ ^ k) m').toMonoidHom` is the conjugate `g ↦ τ'(g^{σ₀^k})`.
- `AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π σ P` (module
  `Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData`), over a
  nonarchimedean local field `K` given by instances, for a nontrivial unitary additive character
  `ψ` and an additive Haar measure `ν` of `K`: for positive ranks, `L(s, π × σ) = 1 / P(q^{-s})`
  in the sense of the JPSS zeta integrals (`IsPadicSymmetricLPolynomial`), where `q` is the
  residue cardinality of `K`; `False` at rank zero.
- `(LocalFieldData.ofInstances K).residueCardinality`: the residue cardinality `q_K`.

## Statement

`F : Type u` is a nonarchimedean local field of characteristic zero, `E : Type v` a
nonarchimedean local field with `[Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`,
`σ₀ : E ≃ₐ[F] E` and `d m m' : ℕ` with `IsCyclicAlgebra σ₀ d`, `0 < m` and `0 < m'`, `κ` a
continuous character `Fˣ →* Circle` with `κ.ker = LocalClassField.normSubgroup F E`, `b` an
`F`-basis of `E`, and `e₀ e₀' : E` nonzero with `σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀` and
`σ₀ e₀' = (-1) ^ (m' * (d - 1)) * e₀'`. Let

- `τ : Representation ℂ (GeneralLinear m E) W` (`W : Type uW`) and
  `τ' : Representation ℂ (GeneralLinear m' E) W'` (`W' : Type uW'`) be irreducible, with
  `hτ : JacquetLanglands.IsSquareIntegrable τ` and `hτ' : JacquetLanglands.IsSquareIntegrable τ'`;
- `π : Representation ℂ (GeneralLinear (m * d) F) V` (`V : Type uV`) and
  `π' : Representation ℂ (GeneralLinear (m' * d) F) V'` (`V' : Type uV'`) be irreducible, with
  `hπ : IsAdmissible π` and `hπ' : IsAdmissible π'`;
- `A`, `A'` be linear endomorphisms of `V`, `V'` and `c c' : ℂ` with
  `IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c` and
  `IsKappaLift b κ σ₀ e₀' τ' hτ'.isAdmissible π' hπ' A' c'`.

Then there exist

- nontrivial unitary additive characters `ψF` of `F` and `ψE` of `E`, additive Haar measures
  `νF` of `F` and `νE` of `E`,
- `f : ℕ` with `q_E = q_F ^ f`,
- polynomials `P` and `Q k` (`k : ℕ`) with `IsPadicRankLPolynomial ψF νF π π' P`, and
  `IsPadicRankLPolynomial ψE νE τ (τ' ∘ σ₀^k) (Q k)` for every `k < d`,

such that `P = ∏_{k ∈ range d} (Q k).comp (X ^ f)`.

## Reading

With `L(s, π × π') = 1 / P(q_F^{-s})`, `L(s, τ × (τ' ∘ σ₀^k)) = 1 / Q_k(q_E^{-s})` and
`q_E^{-s} = (q_F^{-s})^f`, the identity `P(X) = ∏_k Q_k(X^f)` says
`L(s, π × π') = ∏_k L(s, τ × (τ' ∘ σ₀^k))` for all `s`; conversely that equality of functions of
`s` gives the polynomial identity, because `q_F^{-s}` takes infinitely many values. The exponent
`f` is the residue degree of `E/F`.

## Formulation

- **The source.** Henniart–Herb, 8.1, Theorem (B) (printed p. 173): for discrete series
  representations `τ`, `τ'` with lifts `π`, `π'`,
  `L(π × π', s) = ∏_{g ∈ Gal(E/F)} L(τ × τ'^g, s)`, together with an identity of `ε`-factors that
  is not stated here. In their proof (8.14, printed p. 180) `τ'` is a representation of
  `GL(m', E)` for an arbitrary positive integer `m'`, and `π'` a representation of
  `GL(m'd, F)`; the statement allows `m' ≠ m` accordingly.
- **Discrete series.** A discrete series representation is an irreducible representation that
  is square-integrable modulo the centre; the statement uses
  `JacquetLanglands.IsSquareIntegrable`.
- **The elements `e₀`, `e₀'`.** The transfer factor of Henniart–Herb 3.3 for `GL_m(E)` uses an
  element `e₀` with `σ₀ e₀ = (-1)^{m(d-1)} e₀`; the lifting relation for `τ'` uses the
  corresponding element for the rank `m'`. The statement takes them independently.
- **Galois conjugates.** `IsCyclicAlgebra σ₀ d` makes `Gal(E/F)` the cyclic group of the
  `σ₀^k`, `0 ≤ k < d`. The product runs over the whole group, so whether `τ'^g` means `τ' ∘ g`
  or `τ' ∘ g⁻¹` does not matter.
- **Which lift.** `π` and `π'` are any irreducible admissible representations with
  `IsKappaLift` for `τ` and `τ'`, for the same `κ`.
- **Characters, measures and `f`.** The statement asserts the identity for some `ψF`, `νF`,
  `ψE`, `νE` and some `f` with `q_E = q_F ^ f`, which is weaker than the identity for all
  choices; it also asserts that the L-polynomials of these pairs exist for the chosen data. This
  is the form of `CyclicInductionKappaLiftSelfPairLFactorStatement`, which is the special case
  `τ' = τ̌`, `π' = π̌` (see `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorReduction`).

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page = printed
page − 130). Theorem 8.1, printed p. 173; its proof, 8.14–8.16, printed pp. 180–184, is global:
it uses the functional equation of global L-functions for pairs (Jacquet, Piatetski-Shapiro and
Shalika) and the global automorphic induction of §§7–8.
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
