# Generic unitary representations of `GL_n` over a local field given by instances

The module `Langlands.Representation.Classification.LocalFieldUnitaryGenericStatement`
states three results of the classification of Bernstein, Tadić and Zelevinsky
for `GL_n(K)`, `K` a nonarchimedean local field of characteristic zero given
by instances (`[IsNonarchimedeanLocalField K] [CharZero K]`), as proposition
definitions:

- `LocalFieldUnitaryGenericExhaustionStatement`,
- `LocalFieldSquareIntegrablePairIrreducibilityStatement`,
- `LocalFieldTemperedHermitianProductUnitarityStatement`,

and their conjunction `LocalFieldUnitaryGenericClassificationStatements`. It
proves none of them. The statements of the same classification in
`UnitaryGenericStatement`, `SegmentGenericStatement` and
`TadicComplementarySeriesStatement` are written for `PadicField p` with
`PadicField.TopologicalData` and smooth representations in the category
`SmoothRep`; the statements here use the instance form of the field, plain
`Representation ℂ (GeneralLinear n K) V`, and the induction
`LocalFieldData.normalizedProductInduced` of
`Langlands/AllField/Representation/Induction/BlockFactors.lean` with
`LocalFieldData.ofInstances K`, which is the form of the statements on
cyclic automorphic induction (`CyclicInductionDiscreteSeriesLiftStatement`).

## Conventions

`ν^s` is the twist `realPowerTwist (determinantNorm K n) s`, by the real power
of the residue-normalized absolute value of the determinant. Products are
normalized inductions from standard upper block parabolic subgroups;
`Shahidi.twoBlocks n n'` and `Shahidi.pairFamily` give the two-block case.
Square-integrability is `JacquetLanglands.IsSquareIntegrable` (admissible,
unitary central character, matrix coefficients square-integrable modulo the
centre for every Haar measure); temperedness is `BaseChange.IsTemperedRep`
(the same with `L^{2+ε}` for every `ε > 0`); unitarizability is
`IsUnitarizable` (an invariant positive definite Hermitian form);
genericity is `Whittaker.IsGeneric` (irreducible, admissible and with a
nonzero Whittaker functional) for a nontrivial continuous unitary additive
character, after reindexing along `r + 1 = n`.

`HasHermitianSymmetricExponents B π s` says that the family `(π_a, s_a)`,
indexed by the blocks of `B`, is stable under `(π, s) ↦ (π, -s)`: there is a
permutation `e` of the blocks with `s_{e a} = -s_a` and `π_{e a}` isomorphic
to `π_a` once `GL_{n_{e a}}` is identified with `GL_{n_a}` along the equality
of their sizes (`GeneralLinear.reindex (finCongr h)`).

## The exhaustion

`LocalFieldUnitaryGenericExhaustionStatement`: let `τ` be a unitarizable
representation of `GL_n(K)` that is generic for some nontrivial continuous
unitary additive character (so `n > 0`, and `τ` is irreducible and
admissible). Then there are a block shape `B` of `n`, irreducible
square-integrable representations `η_a` of the blocks `GL_{n_a}(K)` on spaces
in `Type (max u uW)` and real `s_a` with `|s_a| < 1/2`, with `(η_a, s_a)`
Hermitian symmetric, and an isomorphism

```text
τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}.
```

This is Henniart–Herb 2.3, Lemma (printed p. 137, from Bernstein): the
unitary generic representations are the irreducible
`I(δ₁, …, δ_r, ν^{t₁}δ'₁, ν^{-t₁}δ'₁, …)` with `δ_i`, `δ'_j` square-integrable
and `t_j ∈ (0, 1/2)`. It follows from Tadić's Theorem D (printed
pp. 338–339): a unitary irreducible representation is a product of
representations `u(δ, k)` and `ν^α u(δ, k) × ν^{-α} u(δ, k)` with
`0 < α < 1/2`, and the product is generic only if every `k` is `1`
(Zelevinsky, Theorem 9.7 (b) and §9.10; Henniart 2000, Appendix A.2), and
`u(δ, 1) = δ`. The same exhaustion over `PadicField p` is
`Langlands.Classification.UnitaryGenericExhaustion`.

## Two twisted square-integrable representations

`LocalFieldSquareIntegrablePairIrreducibilityStatement`: for irreducible
square-integrable `η` of `GL_n(K)` and `η'` of `GL_{n'}(K)` (`n, n' > 0`) and
real `s`, `s'` with `|s - s'| < 1`, the product `ην^s × η'ν^{s'}` is
irreducible.

Derivation: `η = ⟨Δ⟩` and `η' = ⟨Δ'⟩` for segments
`Δ = [ρν^{-(ℓ-1)/2}, ρν^{(ℓ-1)/2}]` and `Δ'` of the same form with unitary
cuspidal `ρ`, `ρ'` (Zelevinsky §9.1 and Theorem 9.3; Henniart–Herb 2.1); so
`ην^s = ⟨Δν^s⟩` has a segment with centre `s`. Two linked segments lie on
one line `ρν^ℤ` and, ordered by their beginnings, both their beginnings and
their ends differ by positive integers, so their centres differ by at least
`1`. Hence `Δν^s` and `Δ'ν^{s'}` are not linked, and the product of the two
essentially square-integrable representations is irreducible by
Zelevinsky, Theorem 9.7 (a) (printed pp. 198–199).

## Unitarity of the products

`LocalFieldTemperedHermitianProductUnitarityStatement`: for irreducible
tempered `π_a` and a Hermitian symmetric family `(π_a, s_a)` with
`|s_a| < 1/2`, the product `π₁ν^{s₁} × ⋯ × π_rν^{s_r}` is unitarizable.

Derivation: an irreducible tempered representation is a product
`δ₁ × ⋯ × δ_k` of square-integrable ones (Jacquet; Zelevinsky §9; the
statement `TemperedBlockExhaustion` over `PadicField p`). Pairing each
`(π_a, s_a)` with `s_a ≠ 0` with a `(π_b, -s_a)` isomorphic block, the
product becomes, after a permutation of the factors, a product of
square-integrable `δ` and of `ν^α δ × ν^{-α} δ` with `0 < α < 1/2`, that is of
elements of Tadić's set `B` with `k = 1`. Tadić's Theorem D (i) (printed
p. 339) says that such a product is irreducible and unitarizable. A product
whose factors are permuted has the same composition factors (Zelevinsky,
§1.9, commutativity of the ring `R`), so the original product is irreducible
and isomorphic to it, hence unitarizable.

For unitarizable, not necessarily tempered, `π_a` the conclusion can fail:
for square-integrable `δ` the complementary series `π = ν^{2/5}δ × ν^{-2/5}δ`
is irreducible and unitarizable, `ν^{3/10}π × ν^{-3/10}π` is the irreducible
product of `ν^{7/10}δ`, `ν^{1/10}δ`, `ν^{-1/10}δ`, `ν^{-7/10}δ` (no two of these
exponents differ by an integer), and it is not unitarizable: its Langlands
data are `(δ, ±7/10)` and `(δ, ±1/10)`, while by Theorem D (ii) a unitarizable
representation is a product of elements of `B`, and the products of elements
of `B` built from `δ` have Langlands data `(δ, x)` with `x` in unions of the
sets `{0}`, `{±α}`, `{(k-1)/2 - i : 0 ≤ i < k}` and
`{(k-1)/2 - i ± α : 0 ≤ i < k}` (`0 < α < 1/2`, `k ≥ 2`), none of which
fits. This is why the statement asks for tempered `π_a`.

## Sources

- M. Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)*, Ann. Sci.
  ENS (4) 19 (1986), 335–382. `tadic-1986-unitary`, SHA-256
  `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`.
  Theorem D, printed pp. 338–339; Theorem 2.5 (Bernstein), printed p. 346.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980),
  165–210. `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  §1.9; §§9.1–9.7 and 9.10, printed pp. 197–199 and 201.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  2.1–2.3, printed pp. 136–137.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique*, Invent. Math. 139 (2000), 439–455.
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  Appendix A.2, printed p. 453.
