# The cyclic cuspidal fibre from totally complex pair theory

`cyclicCuspidalFiberTC` proves `CyclicCuspidalFiberTCStatement.{uF, uE, uS, uT}`.
Let \(F\) be a totally complex number field with compact additive adelic
quotient and let \(E/F\) be a cyclic Galois extension of any finite degree.
For two actual cuspidal classes `c` and `d` of rank `r + 1` over \(F\),
with supplied spectral systems `s` and `t` whose residue-degree powers agree
at cofinitely many finite places, the theorem gives a Hecke character `χ` of
\(F\), trivial on the idele-class norm image from \(E\), such that `d` is the
finite-order determinant twist of `c` by `χ`. The four universes of the
statement are kept: \(F\) and \(E\) in `uF` and `uE`, and the two
presentations in `uS` and `uT`.

## Implemented proof

The proof is one application of the fieldwise theorem
`cyclicCuspidalFiberAtReduction F E` of the module
`CyclicCuspidalFiberReduction`, whose conclusion is
`CyclicCuspidalFiberAt.{uF, uE, uS, uT} F E`. Its three premises are
supplied as follows.

- **Partial pair functions and nonvanishing on `Re s = 1`.** The premise
  `CuspidalPairBoundaryNonvanishingAt.{uF, max uS uT} F` is
  `cuspidalPairBoundaryNonvanishingTC F`. It is used with the presentation
  universe `max uS uT`, so that the presentations of both supplied classes,
  lifted to that universe, can be paired with one another. For two cuspidal
  realizations over \(F\) with unitary central characters and any finite set
  containing the exceptional places of both presentations, it provides a
  meromorphic function represented by the partial Rankin–Selberg Euler
  product, and every such function has nonpositive order at each point
  \(1 + iy\).
- **The cyclic norm character and its local orders.**
  `HeckeCharacter.cyclicNormKernelCharacter F E` gives a Hecke character
  `η` of \(F\) whose kernel is exactly the idele-class norm image from
  \(E\) (`HasNormKernel E`); `HasNormKernel.isTrivialOnNorm` gives its
  norm triviality. `HeckeCharacter.cyclicNormKernelUnramifiedOrder F E η`
  gives, for cofinitely many finite places `v` of \(F\), that `η` is
  unramified at `v` and that for every place `w` of \(E\) above `v` the
  ramification index is one and the order of `η.finiteUniformizerValue v`
  is the residue degree of `w` over `v`. The proof keeps only the last
  equality, which is the premise of the reduction.
- **Exact orders at one for equal ranks.** For two realizations of the
  same rank `r + 1` with unitary central characters,
  `cuspidalPartialPairOrderOneTC F r r` gives order `-1` at `s = 1` for a
  contragredient pair and order `0` otherwise. Its contragredient condition
  is `∃ hrt : r = r, (hrt ▸ T.realization).IsContragredientOf V.realization`;
  since the rank equality is `rfl`, this is
  `T.realization.IsContragredientOf V.realization`, the condition in the
  premise of the reduction, in both directions.

Total complexity of \(F\) enters only through the two analytic theorems.
The norm-kernel character and its local orders are available for every
cyclic extension of number fields.

## The fieldwise argument

`cyclicCuspidalFiberAtReduction` follows the proof of Arthur–Clozel,
Theorem III.3.1. It chooses realizations `T`, `U` and presentations `P`,
`Q` witnessing the two spectral attachments. Where the source says "we may
assume \(\pi, \pi'\) unitary", the Lean proof twists both realizations by
one Hecke character `μ` (`cyclicCuspidalCommonNormalization`) to obtain
realizations `T₀` and `U₀` with unitary central characters whose
presentations, lifted to the universe `max uS uT`, still have equal
residue-degree powers at cofinitely many places. The source's
contragredient \(\tilde\pi'\) is a unitary contragredient `V` of `U₀`
(`cuspidalUnitaryContragredientExistence`) with a presentation `R`
(`cuspidalContragredientPresentationExistence`).

With `d = [E : F]`, the character `η` satisfies `η ^ d = 1`
(`IsTrivialOnNorm.pow_finrank_eq_one`). At cofinitely many places the
order `f` of `η.finiteUniformizerValue v` is a positive residue degree
dividing `d`, the value is a primitive `f`-th root of unity, and the
`f`-th powers of the two normalized spectra agree. From these local data
`cyclicCuspidalPairProduct` gives one finite set `S` of places such that,
for all partial pair functions `L i` of `(T₀ ⊗ η^i, V)` and `M i` of
`(U₀ ⊗ η^i, V)` with `i < d`, the sums of the orders at `s = 1` of the
`L i` and of the `M i` are equal. This is the source's equality of the two
products of `d` partial L-functions. Its local input is the identity
\(\prod_{k=0}^{d-1} (1 - \zeta^k y) = (1 - y^f)^{d/f}\) for a primitive
\(f\)-th root of unity \(\zeta\) with \(f \mid d\): at each such place the
product of the `d` local pair factors depends only on the `f`-th powers of
the two spectra (`cyclicCuspidalLocalProduct`). The source indexes the
powers by \(i = 1, \dots, d\); since `η ^ d = 1`, the Lean indices
\(0, \dots, d - 1\) give the same characters.

The function `M 0` has order `-1`, because `U₀` is a contragredient of
`V`, and every `M i` has nonpositive order at one by the boundary
nonvanishing, so the right sum is at most `-1`. If no `T₀ ⊗ η^i` were a
contragredient of `V`, every `L i` would have order `0` and the left sum
would be `0`. Hence some `T₀ ⊗ η^i` is a contragredient of `V`; uniqueness
of the contragredient (`IsContragredientOf.nonempty_equivalence`) gives an
equivalence of `T₀ ⊗ η^i` with `U₀`. Determinant twists commute, so
twisting this equivalence by `μ⁻¹` cancels the normalization, and the
result is the finite-order determinant twist of `c` by the norm-trivial
character `η^i` onto `d`.

The source uses the continuation of the partial L-functions to
\(\operatorname{Re} s = 1\), their nonvanishing there, and the existence
of \(\lim (s - s_0) L^S(s)\) (its (2.2) and (2.3)). The Lean argument
uses these facts only at \(s = 1\), in the form of meromorphic orders: the
exact orders `-1` and `0` of `cuspidalPartialPairOrderOneTC` and the
nonpositive orders of `cuspidalPairBoundaryNonvanishingTC`.

## Original source

James Arthur and Laurent Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120
(1989), registered as `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`:
Chapter III, Theorem 3.1 and its proof, printed p. 201 (PDF p. 215); the
partial pair L-function properties (2.1)–(2.3) of §2, printed p. 200
(PDF p. 214).

This module proves the fibre statement over totally complex lower fields
only; it does not prove `CyclicCuspidalFiberStatement` for arbitrary
lower fields.
