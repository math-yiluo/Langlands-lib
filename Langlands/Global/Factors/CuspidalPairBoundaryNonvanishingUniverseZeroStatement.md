# Nonvanishing of partial cuspidal pair L-functions on `Re s = 1`, number fields in `Type`

**Scope.** The module
`Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroStatement`
states one proposition and proves nothing:

- `Langlands.Global.CuspidalPairBoundaryNonvanishingUniverseZeroStatement`.

Its value is `Langlands.Global.CuspidalPairBoundaryNonvanishingStatement.{0, uQ}`:
the published statement of Shahidi (1981), Theorem 5.2, for actual cuspidal
realizations with unitary central characters, with the universe of the number
field set to `0`. The module adds no definition and no convention. All vocabulary
is that of
[CuspidalPairBoundaryNonvanishingStatement.md](CuspidalPairBoundaryNonvanishingStatement.md),
which records the sources, the normalizations and the match of each hypothesis
with the source.

## 1. The proposition

`CuspidalPairBoundaryNonvanishingUniverseZeroStatement.{uQ}` has one universe
parameter, the factor universe `uQ` of the spectral presentations. Unfolding the
definition of `CuspidalPairBoundaryNonvanishingStatement` at `u = 0`, it says the
following.

The hypotheses are:

- a number field `F : Type` with `[CompactSpace (AdeleQuotient F)]`, the instance
  needed by `CuspidalOperatorRealization`;
- ranks `r t : ℕ`;
- actual cuspidal realizations `T : CuspidalOperatorRealization F r` and
  `T' : CuspidalOperatorRealization F t` of `GL_(r+1)` and `GL_(t+1)`, with
  `HasUnitaryCentralCharacter T` and `HasUnitaryCentralCharacter T'`;
- spectral presentations `P : CuspidalSpectralPresentation.{0, uQ} T` and
  `P' : CuspidalSpectralPresentation.{0, uQ} T'`;
- a finite set `S : Finset (FinitePlace F)` with `hP : P.exceptional ⊆ S` and
  `hP' : P'.exceptional ⊆ S`.

The conclusion has two conjuncts:

1. **existence:** some `L : ℂ → ℂ` satisfies
   `CuspidalPairBoundaryNonvanishing.IsPartialPairLFunction P P' hP hP' L`. That
   is, `L` is meromorphic on `ℂ`, and for some real `σ` and every `s` with
   `σ < Re s` the sum
   `∑_(v ∉ S) ‖partialEulerFactor P P' hP hP' v s - 1‖` converges and the product
   of `partialEulerFactor P P' hP hP' v s` over the finite places outside `S` has
   value `L s` (`HasProd`);
2. **nonvanishing:** every such `L` satisfies
   `meromorphicOrderAt L (1 + y * Complex.I) ≤ 0` for every real `y`.

Here `partialEulerFactor P P' hP hP' v s` is the unramified factor
`∏_(i,j) (1 - a_i b_j q_v^(-s))⁻¹`, with `a`, `b` the Satake spectra that the two
presentations supply at `v` and `q_v` the cardinality of the residue field. In
Mathlib's convention zeros have positive order, poles negative order, and `⊤` is
the order of a function vanishing identically near the point. So `≤ 0` says that
`L` has no zero at `1 + iy`; a pole is allowed, as at `s = 1` for a
contragredient pair.

## 2. Source

"p." is the printed page and "PDF" the page of the registered file.

| Source ID | SHA-256 | Locator |
|---|---|---|
| `shahidi-1981-certain-l` | `66e7148a9c31eaf9318e7936141ae6083587fbf15e3e239af244826572483ea4` | Theorem 5.2, p.353 (PDF 58); Theorem 5.1 and its hypotheses, p.351 (PDF 56) |

F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), Theorem 5.2:
for irreducible admissible cuspidal (non-degenerate) representations `π`, `π'`
of `GL_n(A)` and `GL_m(A)`, with `L_S(s, π × π') = ∏_(v ∉ S) L(s, π_v × π'_v)`
the partial product of the Jacquet–Shalika local L-functions, the value
`L_S(1 + it, π × π')` is nonzero for every real `t`. Shahidi states the theorem
over every number field. The published statement expresses it for actual
cuspidal realizations in the Library's vocabulary; its Markdown (§§1–5)
explains the match of the hypotheses (`r + 1`, `t + 1` are `n`, `m`; unitarity;
the set `S`), the Satake normalization, the meaning of "nonzero" at a pole, and
the existence conjunct, which the source takes from the meromorphic continuation
of the partial L-function.

## 3. Relation to the universe-polymorphic statement

`CuspidalPairBoundaryNonvanishingStatement.{u, uQ}` quantifies over number fields
`F : Type u`. The proposition here is its instance at `u = 0`, by definition:
the two are the same Lean proposition, so each implies the other at that
universe by `Iff.rfl`, and a proof of the universe-polymorphic statement gives
this one by instantiating `u`. Number fields are usually given in `Type` (for
example `ℚ` and its finite extensions constructed in Mathlib), which is the case
this proposition covers. Nothing is asserted here about fields in higher
universes, and the factor universe `uQ` of the spectral presentations is not
restricted.

## 4. Provenance

The proposition is derived from the published
`CuspidalPairBoundaryNonvanishingStatement` by fixing its first universe
parameter. It has no content beyond that statement at number fields in `Type`,
and the same source, Shahidi (1981), Theorem 5.2.
