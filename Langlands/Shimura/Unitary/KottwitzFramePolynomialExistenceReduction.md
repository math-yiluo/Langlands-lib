# The right-frame Kottwitz polynomial over the field of definition, from its two inputs

The module proves one theorem in `Langlands.Shimura.KottwitzLocal`:

`framePolynomialExistence_of_parameter_of_sphericalBaseChange σ n hΦ hpar hbc :
FramePolynomialExistenceStatement.{u, v, w, uL, uV} σ n hΦ`

from two hypotheses:

- `hpar : KottwitzUnramified.SphericalParameterExistenceStatement.{u, v, w, uL, uV, uL} σ n`,
  the existence of principal-series parameters (module `KottwitzSphericalParameterStatement`),
  used with `Ω = AlgebraicClosure L`, which lives in the universe `uL` of `L`;
- `hbc : SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ` at an arbitrary universe
  `uU`, the existence of Kottwitz's test data and spherical base changes `f_j` (module
  `KottwitzSphericalExistenceStatements`).

The conclusion is the second proposition of `KottwitzSphericalExistenceStatements`: if
`0 < n`, then for every prime `p`, unramified chart `c` at `p`, `θ : ℂ → ℚ̄_p`, signature
function `nfun` with `nfun i + nfun (ī) = n`, field `L` of characteristic zero, admissible
smooth representation `π` over `L` with `c.IsSphericalIrreducible (AlgebraicClosure L) π`, and
square root `s` of `p` in `L̄ = AlgebraicClosure L`, there is `P ∈ L[X]` with
`IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`.

## Mathematical content

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), states on printed p. 657 that the polynomial `P(π_p, E_v)` has
coefficients in the field of definition `L` of `π_p`. The proof here derives this from the
identity `tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` of §5, printed p. 662: the root power sums of
the polynomial are the traces `tr π_p(f_j)` of functions `f_j` with rational values, so they
lie in `L`, and a polynomial over `L̄` whose root power sums lie in `L` has coefficients in
`L`. The Satake
parameter itself exists by Cartier, *Representations of p-adic groups: a survey*,
Proc. Sympos. Pure Math. 33, part 1 (1979), §4.2–4.4.

## Proof

Fix the data of the conclusion.

1. *Parameter.* `hpar` with `Ω = L̄` gives `ξ : c.torus →* L̄ˣ` with
   `c.HasPrincipalSeriesParameter π ξ`; its hypotheses are `0 < n`, the admissibility of `π`
   and `c.IsSphericalIrreducible L̄ π`.
2. *Normalized lift.* `exists_isNormalizedLift`, with the injectivity of the embedding of
   local cocharacters `embeddingCochar_injective`, gives `t` with `IsNormalizedLift c θ s ξ t`.
3. *The polynomial over `L̄`.* Put `Q = kottwitzFramePolynomialOf θ hΦ nfun hconj s t`. It is
   monic (`kottwitzFrameCharpoly_monic`), has nonzero constant term
   (`kottwitzFrameCharpoly_eval_zero_ne_zero`) and splits over the algebraically closed `L̄`.
4. *Root power sums lie in `L`.* `IsSphericalIrreducible` contains
   `IsUnramifiedAt (rationalPrimePlace p) K`. For every `k ≥ 1`, `hbc` therefore gives a test
   datum `D : TestDatum c θ nfun k` and a spherical base change `B` for it, and
   `sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf` (module
   `KottwitzSphericalTraceParameter`) shows that `rootPowerSum Q k` is the image in `L̄` of
   the trace `sphericalHeckeTrace π.representation B.fj ∈ L`.
5. *Descent.* `L̄` is Galois over `L` since `L` has characteristic zero. The coefficient
   descent lemma `RightFrame.exists_polynomial_map_eq_of_eventual_rootPowerSum_mem_range`
   (module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceInputs`) gives
   `P ∈ L[X]` with `P.map (algebraMap L L̄) = Q`.

Then `⟨ξ, t, hξ, ht, P.map (algebraMap L L̄) = Q⟩` is the witness of
`IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`.

The theorem leaves both inputs as hypotheses; this file does not prove
`SphericalParameterExistenceStatement` or `SphericalBaseChangeExistenceStatement`. The module
`KottwitzFramePolynomialExistenceProof` applies the theorem to their proofs
`KottwitzUnramified.sphericalParameterExistence` and `sphericalBaseChangeExistence`.
