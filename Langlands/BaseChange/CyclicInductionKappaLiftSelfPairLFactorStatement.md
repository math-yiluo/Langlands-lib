# The self-pair L-factor of a `κ`-lift of a discrete series

The module `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement` states, as
the proposition `CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}`, that for an
irreducible admissible `κ`-lift `π` of an irreducible square-integrable representation `τ` of
`GL_m(E)`, the Rankin–Selberg L-function of `π × π̌` is the product of those of the pairs
`τ × (τ ∘ σ₀^k)ˇ`, `0 ≤ k < d`:

`L(s, π × π̌) = ∏_{0 ≤ k < d} L(s, τ × (τ ∘ σ₀^k)ˇ)`.

This is Henniart–Herb, 5.1, Theorem (b), for `τ' = τ̌`, in the form used in their proof of
Proposition 5.5. The module states the proposition and does not prove it.

## Notation (Library)

- The setting (`IsCyclicAlgebra σ₀ d`, `κ` with kernel `LocalClassField.normSubgroup F E`,
  the basis `b`, the element `e₀`, `IsKappaLift`) is that of
  `CyclicInductionDiscreteSeriesTemperedStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement`); see its page and that
  of `CyclicInductionKappaLiftSupercuspidalStatement`.
- `JacquetLanglands.IsSquareIntegrable τ` (module
  `Langlands.JacquetLanglands.EssentiallySquareIntegrable`): admissible, with unitary central
  character and matrix coefficients square-integrable modulo the centre.
- `smoothContragredient ρ` (module `Langlands.Representation.Smooth.Contragredient.Definitions`):
  the smooth contragredient `ρ̌`.
- `entrywiseAut (σ₀ ^ k) m`: the automorphism of `GL_m(E)` applying `σ₀^k` to the entries, so
  `τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom` is the conjugate `g ↦ τ(g^{σ₀^k})`.
- `AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π σ P` (module
  `Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData`), over a
  nonarchimedean local field `K` given by instances, for a nontrivial unitary additive character
  `ψ` and an additive Haar measure `ν` of `K`: for positive ranks, `L(s, π × σ) = 1 / P(q^{-s})`
  in the sense of the JPSS zeta integrals (`IsPadicSymmetricLPolynomial`; `P` has constant term
  `1` and `1 / P(q^{-s})` generates the span of the zeta integrals), where `q` is the residue
  cardinality of `K`; `False` at rank zero.
- `(LocalFieldData.ofInstances K).residueCardinality`: the residue cardinality `q_K`.

## Statement

The binders are those of `CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}`:
`F : Type u` a nonarchimedean local field of characteristic zero, `E : Type v` a
nonarchimedean local field with `[Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`,
`σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d` and `0 < m`, a continuous
`κ : Fˣ →* Circle` with `κ.ker = LocalClassField.normSubgroup F E`, an `F`-basis `b` of `E`, and
`e₀ ≠ 0` with `σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀`. For every
`τ : Representation ℂ (GeneralLinear m E) W` (`W : Type uW`) that is irreducible and satisfies
`hτ : JacquetLanglands.IsSquareIntegrable τ`, and every irreducible
`π : Representation ℂ (GeneralLinear (m * d) F) V` (`V : Type uV`) with `hπ : IsAdmissible π`,
a linear endomorphism `A` of `V` and `c : ℂ` such that
`IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c`, there exist

- nontrivial unitary additive characters `ψF` of `F` and `ψE` of `E`, additive Haar measures
  `νF` of `F` and `νE` of `E`,
- `f : ℕ` with `q_E = q_F ^ f`,
- polynomials `P` and `Q k` (`k : ℕ`) with
  `IsPadicRankLPolynomial ψF νF π (smoothContragredient π) P`, and
  `IsPadicRankLPolynomial ψE νE τ (smoothContragredient (τ ∘ σ₀^k)) (Q k)` for every `k < d`,

such that `P = ∏_{k ∈ range d} (Q k).comp (X ^ f)`.

## Reading

With `L(s, π × π̌) = 1 / P(q_F^{-s})` and `L(s, τ × (τ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})`, and
`q_E^{-s} = (q_F^{-s})^f`, the identity `P(X) = ∏_k Q_k(X^f)` says
`L(s, π × π̌) = ∏_k L(s, τ × (τ ∘ σ₀^k)ˇ)` for all `s`. Conversely, that equality of functions
of `s` gives the polynomial identity, because `q_F^{-s}` takes infinitely many values. The
exponent `f` is the residue degree of `E/F`: it is determined by `q_E = q_F ^ f`, since
`q_F > 1`.

## Formulation

- **The source.** Henniart–Herb, 5.1, Theorem (b) (printed p. 151): for essentially
  square-integrable `τ`, `τ'` of `GL_m(E)` with lifts `π`, `π'`,
  `L(π × π', s) = ∏_{g ∈ Gal(E/F)} L(τ × τ'^g, s)` (with the corresponding identity of
  `ε`-factors, not stated here). In the proof of Proposition 5.5 (printed p. 152) they apply it
  with `τ' = τ̌` and `π' = π̌`: `L(π × π̌, s) = ∏_g L(τ × τ̌^g, s)`.
- **Galois conjugates.** `IsCyclicAlgebra σ₀ d` makes `Gal(E/F)` the cyclic group of the
  `σ₀^k`, `0 ≤ k < d`. The conjugate of the contragredient is the contragredient of the
  conjugate, `(τ̌)^g ≅ (τ^g)ˇ`; the statement writes `(τ ∘ σ₀^k)ˇ`. The product runs over the
  whole group, so whether `τ^g` means `τ ∘ g` or `τ ∘ g⁻¹` does not matter.
- **Which lift.** `π` is any irreducible admissible representation with `IsKappaLift` for `τ`.
  By Henniart–Herb, 3.9, Corollary (ii) (printed p. 143), the twisted characters of the
  irreducible admissible `κ`-stable representations are linearly independent on the regular
  set, so a `κ`-lift of `τ` is unique up to isomorphism; for square-integrable `τ` it is the
  generic lift of Theorem 5.1(a)(i). L-polynomials are invariant under isomorphism
  (`IsPadicRankLPolynomial.congr_equiv`).
- **Square-integrable `τ`.** The statement takes `τ` square-integrable (unitary central
  character), a special case of the essentially square-integrable `τ` of the source.
- **Characters, measures and `f`.** The L-function of a pair does not depend on the additive
  character or on the Haar measure used in the zeta integrals. The statement asserts the
  identity for some `ψF`, `νF`, `ψE`, `νE` and some `f` with `q_E = q_F ^ f`, which is weaker
  than the identity for all choices; it also asserts that the L-polynomials of these pairs exist
  for the chosen data.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page = printed
page − 130). Theorem 5.1, printed p. 151; proof of Proposition 5.5, printed pp. 152–153;
3.9, Corollary, printed p. 143. Theorem 5.1 is deduced there from Theorem 8.1 and
Proposition 4.5(b), and Theorem 8.1 rests on a global trace formula comparison (§§7–8).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
