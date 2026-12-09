# Temperedness and discrete series under restriction to `⁰G`

The module `Langlands.Representation.RealReductive.CompactCentreTempered` (namespace
`Langlands.RealReductive`) states, and does not prove, `CompactCentreTemperedStatement`: for a
linear real reductive group of inner type, the restriction `π ↦ π|⁰G` of a Hilbert
representation of `G` to the group `⁰G` preserves and reflects unitarity on `⁰G`, temperedness
and membership in the discrete series. Together with `CompactCentreTraceTransferStatement`
(module `Langlands.Representation.RealReductive.CompactCentreTraceTransfer`), it lets a
statement about tempered or discrete-series representations of groups with compact centre be
applied to `⁰G` and transported back to `G`.

The predicates are those of the module `Langlands.Representation.RealReductive.Tempered`,
unchanged, applied once to `R` and once to `R₀ = R.zeroReductive hR`, the real reductive
structure on `⁰G` (module `Langlands.Representation.RealReductive.ZeroReductive`). The
restriction `π|⁰G` is `π.restrict R.zeroGroup`, the representation of `R.zeroGroup` on the
space of `π` in which `h` acts by `π(h)` (`HilbertRepresentation.restrict`, module
`Langlands.Representation.RealReductive.CompactCentreTraceTransfer`).

## The statement

`CompactCentreTemperedStatement.{u, v, w}` quantifies over every ring `𝔸 : Type u` that is a
finite-dimensional real algebra with its module topology, every topological group
`G : Type v`, every `R : RealReductiveGroup 𝔸 G` with `hR : R.IsInnerType`, and every
`π : HilbertRepresentation.{v, w} G`; write `R₀ = R.zeroReductive hR`. It asserts:

- *Unitarity on `⁰G`:*
  `IsUnitaryOnZeroGroup R π ↔ IsUnitaryOnZeroGroup R₀ (π|⁰G)`.
- For Borel measurable structures on `R.zeroGroup` and on `R₀.zeroGroup` and measures `μ` on
  `R.zeroGroup` and `μ₀` on `R₀.zeroGroup` with `μ₀.map Subtype.val = μ`:
  - *temperedness:* `IsTempered R π μ ↔ IsTempered R₀ (π|⁰G) μ₀`;
  - *discrete series:* `IsDiscreteSeries R π μ ↔ IsDiscreteSeries R₀ (π|⁰G) μ₀`.

Recall the predicates. `IsUnitaryOnZeroGroup R π` says that `π(g)` preserves the inner product
for every `g ∈ R.zeroGroup`. `IsTempered R π μ` is `IsUnitaryOnZeroGroup R π` together with:
for every real `p > 2` and all `K`-finite vectors `v`, `w` of `π`, `K = R.maximalCompact`, the
coefficient `g ↦ ⟪v, π(g) w⟫` on `R.zeroGroup` lies in `L^p(μ)` (`HasLpCoefficients`).
`IsDiscreteSeries R π μ` is the same with `p = 2`; it does not ask for irreducibility. For
`R₀` the group `R₀.zeroGroup` is a subgroup of `R.zeroGroup`, its maximal compact subgroup is
`R₀.maximalCompact`, and the coefficients are functions on `R₀.zeroGroup`.

The measures are related by pushing `μ₀` forward along the inclusion
`R₀.zeroGroup → R.zeroGroup`, which is a bijection (`R₀.zeroGroup = ⊤`, clause (o) of
`CompactCentreTraceTransferStatement`); a Haar measure on `⁰G` corresponds in this way to a
Haar measure on `R₀.zeroGroup`. The unitarity equivalence does not involve a measure and is
stated outside the quantifier over measures.

No hypothesis on the action of the split component `A_G` is made: the three conditions
concern the action of `⁰G` only, and they do not ask that `A_G` act unitarily. For
`GL₁(ℝ)`, the representation `x ↦ |x|` on `ℂ` is trivial on `⁰G = {±1}` (Wallach 1988,
2.2.3, Example (1), printed p. 49), so it is unitary on `⁰G`, and for a finite measure `μ`
on the finite group `⁰G`, such as a Haar measure, it is tempered and in the discrete series in
the sense of the module `Tempered`, though it is not unitary on `G`.

## Role

The definitions of the module `Tempered` are made on `⁰G` so that they apply to every group of
inner type, including those with non-compact centre, and so that twists by positive
characters of `G` trivial on `⁰G` stay in the class. A source theorem about tempered
representations or the discrete series is usually stated for groups with compact centre, or
for representations unitary on `G`. This statement says that the passage to `⁰G` of
`CompactCentreTraceTransferStatement`, which gives a group with compact centre, does not
change these predicates, so such a theorem can be applied to `π|⁰G` and read back for `π`.

## Comparison with the classical discrete series

Borel–Wallach 2000, 0.2.8, printed p. 4, define the discrete series of `G` as the irreducible
representations, unitary on all of `G`, whose coefficients have absolute values square
integrable on `G/C(G)`, `C(G)` the centre of `G`, for the invariant quotient measure. For `π`
irreducible and unitary on all of `G`, this agrees with `IsDiscreteSeries R π μ` when `μ` is
a nonzero Haar measure on `⁰G` and the measure on `G/C(G)` is the compatible quotient Haar
measure, by the following argument (not part of the statement, which quantifies over
arbitrary matched Borel measures). The Haar hypothesis is needed: for the trivial
one-dimensional representation of `SL₂(ℝ)` and the Dirac measure at the identity of
`⁰G = SL₂(ℝ)`, every coefficient is constant, hence square integrable for that measure,
while the representation is not in the discrete series, the quotient `PSL₂(ℝ)` having
infinite Haar volume. Under inner type `G = ⁰G × A_G` with `A_G` central (part (i) of
`SplitComponentProductStatement`, module
`Langlands.Representation.RealReductive.SplitComponentProduct`), so
`C(G) = (C(G) ∩ ⁰G) × A_G` and `G/C(G) = ⁰G/(C(G) ∩ ⁰G)`, where `C(G) ∩ ⁰G` is the centre of
`⁰G`, compact by clause (o) of `CompactCentreTraceTransferStatement`. The central character of
an irreducible unitary `π` is unitary, so the absolute values of its coefficients are
functions on `G/C(G)`, and square integrability on `G/C(G)` is square integrability on `⁰G`
of the same coefficients, integrating over the compact group `C(G) ∩ ⁰G` with compatible Haar
measures. `IsDiscreteSeries` asks this only for coefficients of `K`-finite vectors, the
classical definition for all coefficients; for irreducible unitary `π` the two agree, because
one nonzero square-integrable coefficient makes every coefficient square integrable (Wallach
1988, 1.3.2, Lemma, printed p. 23, and its analogue modulo the centre with a central
character, 1.8.2, printed p. 39) and nonzero `K`-finite vectors exist, being dense.
Irreducibility is part of the classical definition and is not implied by `IsDiscreteSeries`:
the sum of two copies of the trivial representation of the compact group `U(1)` satisfies it.
Without unitarity on `G` the character of `A_G` may have absolute value different from `1`;
then the absolute values of the coefficients are not functions on `G/C(G)`, and
`IsDiscreteSeries` extends the classical notion through `⁰G`.

## Sources

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000 (`borel-wallach-2000-continuous-cohomology-2nd-ed`;
  PDF page = printed page + 19). 0.2.8, printed p. 4: the discrete series, irreducible unitary
  representations whose coefficients are square integrable on `G/C(G)`. 0.3.1, printed p. 5:
  groups of "connected type", `Ad G` contained in `Ad(𝔤_ℂ)`, the inner type of the Library;
  0.3.2, printed p. 5: "The group `G` is the direct product of its split component by `⁰G`."
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988
  (`wallach-1988-real-reductive-groups-i`; PDF page = printed page + 20). 1.3.2, printed
  pp. 22–23: for a locally compact separable group, an irreducible unitary representation is
  square integrable if it has a nonzero square-integrable matrix coefficient, and the Lemma
  on printed p. 23: "If `(π, H)` is a square integrable representation of `G` then every
  matrix coefficient of `π` is square integrable." 1.8.2, printed p. 39: an irreducible
  unitary representation with central character `χ` is square integrable modulo the centre
  if some coefficient with nonzero vectors lies in `L²(G; χ)`, square integrable on `Z\G`;
  "The analogue of Lemma 1.3.3 is true in this context" (the Lemma meant is the one printed
  in 1.3.2). 2.2.2–2.2.3, printed pp. 48–49: `⁰G`, the standard split component, and the
  example `GL(n, ℝ)`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665 (`kottwitz-1992-lambda-adic-simple-shimura`),
  (4.1), printed p. 660. For the `ℚ`-group `G` of §1 (printed p. 654), with
  `G(R) = {x ∈ D ⊗_ℚ R | x x* ∈ R^×}` for a division algebra `D` with centre a CM field and
  an involution `*` of the second kind, and `A_G` the split component of its centre (§3,
  printed p. 658): "Since `G/A_G` is anisotropic over `ℚ`", the trace formula (4.1) for a
  smooth function on `G(𝔸)`, compactly supported modulo `A_G(ℝ)⁰` and transforming under
  `A_G(ℝ)⁰` by the central character of `ξ_ℂ`, is a sum over the automorphic representations
  "whose central character is the inverse of that of `ξ_ℂ` on `A_G(ℝ)⁰`". With `A_G(ℝ)⁰`
  acting by a fixed character, the conditions on the remaining part of a representation are
  conditions on `⁰G`, the setting of the predicates of the module `Tempered`.

## Why the statement holds

The module does not prove the statement; the argument is the following. All three conditions
concern only the action of `⁰G`, the `K`-finite vectors and the coefficients as functions on
`⁰G`. Restriction does not change the operators `π(h)`, `h ∈ ⁰G`, so unitarity on `⁰G` is the
same condition on both sides once `R₀.zeroGroup` is identified with `R.zeroGroup`
(`R₀.zeroGroup = ⊤`). The maximal compact subgroup `K = R.maximalCompact` lies in `⁰G`, and
`R₀.maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup` is the Library theorem
`RealReductiveGroup.zeroReductive_maximalCompact`; so the `K`-finite vectors of `π` and of
`π|⁰G` are the same. Finally, the coefficient of `π|⁰G` on `R₀.zeroGroup` is the coefficient
of `π` on `R.zeroGroup` composed with the inclusion `Subtype.val`, a measurable equivalence
for the Borel structures, and `μ` is the pushforward of `μ₀`, so membership in `L^p` is the
same for `μ` and `μ₀`.
