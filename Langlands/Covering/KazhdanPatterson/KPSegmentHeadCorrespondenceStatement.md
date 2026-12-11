# The metaplectic correspondence on cuspidal and essentially square-integrable representations

The module `Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceStatement` states
Proposition 3.16 of Zou, *Local metaplectic correspondence and applications*, for the
Kazhdan–Patterson covers of `GL_r(F)`. The proposition describes which essentially
square-integrable representations `L(ρ, [a, b])` of `GL_r(F)` are lifts of cuspidal genuine
representations. It identifies the genuine representation lifting to `L(ρ, [a, b])` as the
cosocle `L(ρ̃, [0, m' - 1])_ω̃` of a segment on the cover, and shows that every genuine
essentially square-integrable representation has this form. The statement is the proposition
`Langlands.KazhdanPatterson.KPSegmentHeadCorrespondenceStatement`. It is not proved here.

"Lifts to" means the character relation `IsKPCharacterLift` of the module
`Langlands.Covering.KazhdanPatterson.KPCharacterLift`, which is Zou's relation (3.2). Its star
map is `kpTwistedStarMap`, normalized so that `x* = s(xⁿ)` for diagonal `x` on the cover with
twist `c`, as Flicker and Kazhdan require (§4, p. 60); the section "The star map of the twisted
cover" of `KPCharacterLift.md` explains the normalization. Zou's Proposition 3.6 states that, for
a fixed character `ω` of `F^×` trivial on `μ_n(F)` and a fixed genuine character `ω̃` of the
centre of the cover with `ω̃(s(zⁿ)) = ω(z)` (relation (3.1)), this relation is a bijection
between the genuine essentially square-integrable classes with central character `ω̃` and the
essentially square-integrable classes of `GL_r(F)` with central character `ω`. Zou writes
`MC(π̃) = π` for it. That proposition is not part of this statement.

## The data

- `F : Type` is a nonarchimedean local field of characteristic zero (`CharZero F`). The
  element `hζ` provides a primitive `n`-th root of unity in `F`, and `hn : (n : F) ≠ 0`. `H` is the
  Hilbert norm-residue pairing of `F` or its inverse.
- `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
  `G s = (K s).pointwiseMul (determinantTwist H c)` form the family, indexed by the rank `s`, of
  Kazhdan–Patterson covers of `GL_s(F)` with twist `c`. `D s` is local splitting data for `G s`,
  and `ε` is a faithful character of `μ_n(F)`. These binders are those of
  `KPSegmentEssentialSquareIntegrabilityStatement`. Genuine representations are the objects of
  `KPGenuineSmoothRep (G s) (D s).topology ε`.
- `T = LocalFieldData.ofInstances F` is `F` with its own topology, valuation and local-field
  structure. It serves as the topological data of the packaged field
  `AllFieldBZ.LocalFieldPackage.ofField F`, whose carrier is `F`. The segments of `GL` are those
  of `Langlands.AllFieldBZ`.
- `CoverSquareIntegrable r L` says that `L` is irreducible and essentially square-integrable
  modulo the centre (`IsEssentiallySquareIntegrableModuloCenter`) for every Haar measure on the
  quotient of the cover of `GL_r(F)` by its centre, with the Borel σ-algebra. Together with
  genuineness for `ε`, this describes Zou's set `Sqrt(G̃_r)` of genuine essentially
  square-integrable representations.

## The representations `L(ρ, [a, b])` and `L(ρ̃, [0, m' - 1])_ω̃`

On `GL`, a segment `Δ : Segment T` consists of a cuspidal datum `Δ.base` (a rank `R` and a
supercuspidal class of `GL_R(F)`) and a length `m > 0`. Its members are the twists of the base
by `ν^i = |det|^i`, `0 ≤ i < m`, and its degree is `mR`. `IsSegmentHead T Δ π` says that `π` is
an irreducible quotient of the normalized induction `ρ' × ρ'ν × ⋯ × ρ'ν^{m-1}` for a
representative `ρ'` of the base, and that all irreducible quotient maps have the same kernel.
Zou (p. 17) defines `L(ρ, [a, b])`, for real `a`, `b` with `b - a + 1 = m`, as the unique
irreducible quotient of `ρν^a × ⋯ × ρν^b`. With `ρ' = ρν^a` the two agree.

On the cover, a `KPCuspidalSegment` `Δt` consists of an irreducible quasicuspidal genuine
representation `ρ̃ = Δt.val.base` of the cover of `GL_{R̃}(F)`, a reducibility exponent
`s(ρ̃)` (`IsKPReducibilityExponent`), a start `a` and a length `m'`. The predicate
`IsKPSegmentHead … Δt.val ω̃ L` says that `L` is the irreducible cosocle of the normalized
induction of a metaplectic tensor product of `(ρ̃ν^{a s(ρ̃)}, …, ρ̃ν^{(a+m'-1) s(ρ̃)})` for the
central character `ω̃`. This is `L(ρ̃, [a, a + m' - 1])_ω̃` of Kaplan, Lapid and Zou,
Proposition 7.2, which is Zou's Lemma 3.15. Zou's segments on the cover start at `0`, so the
statement takes `Δt.val.start = 0`.

## The assertion

The statement has two conjuncts.

**First conjunct.** Fix a segment `Δ`, a representative `A` of
`Δ.base` with central character `ωρ`, and a representation `π` with `IsSegmentHead T Δ π` and
central character `ω` trivial on `μ_n(F)`. Let `s` be the order of the restriction of `ωρ` to
`μ_n(F)`, in the group of characters of `μ_n(F)`. Since `ν` is trivial on `μ_n(F)`, this is the
order of the restriction of the central character of Zou's `ρ`. Write `r = Δ.degree` and
`m = Δ.length`.

1. If `L` is an irreducible quasicuspidal genuine representation of the cover of `GL_r(F)` with
   `IsKPCharacterLift … L π`, then `s = m`.
2. If `s = m`, every `L` with `CoverSquareIntegrable r L` and `IsKPCharacterLift … L π` is
   quasicuspidal.
3. Let `Δt` be a cuspidal segment on the cover with start `0` and length `m'` such that
   `m' s = m`. Let `Δs` be the segment of `GL` with the same base and length `s`, so that `πs`
   with `IsSegmentHead T Δs πs` is `L(ρ, [a, a + s - 1])`. Suppose the rank `R̃` of `Δt` equals
   `sR` (`h₁`), so that the degree `m'R̃` of `Δt` equals `mR` (`h₂`). Suppose also that the base
   `ρ̃` lifts to `πs`. Then, for every genuine character `ω̃` of the centre of the cover of
   `GL_{m'R̃}(F)` with `ω̃(s(zⁿ)) = ω(z)` for all `z ∈ Fˣ`:
   - some `L` satisfies `IsKPSegmentHead … Δt.val ω̃ L`, that is, the cosocle
     `L(ρ̃, [0, m' - 1])_ω̃` exists;
   - every `L` with `IsKPSegmentHead … Δt.val ω̃ L` lifts to `π`.

   Together these say that `L(ρ̃, [0, m' - 1])_ω̃` exists and lifts to `π`, which is Zou's
   `MC(L(ρ̃, [0, m' - 1])_ω̃) = π`.

**Second conjunct.** For every `r > 0` and every `L` with
`CoverSquareIntegrable r L`, there are a cuspidal segment `Δt` with start `0`, a character
`ω̃` and an `L'` with `IsKPSegmentHead … Δt.val ω̃ L'` such that the pair (degree of `Δt`,
isomorphism class of `L'`) equals `(r, class of L)` in the type of pairs of a rank `s` and an
isomorphism class of smooth representations of the cover of `GL_s(F)`. Thus the degree of `Δt`
is `r` and `L'` is isomorphic to `L` once the two ranks are identified.

The element `s(zⁿ)` is `scalarPowerLift (G _) n z`, the value of the cocycle section on the
scalar matrix `zⁿ`. The lemma `scalarPowerLift_mem_center` gives its centrality because
`μₙ(F)` has exponent dividing `n`. The genuineness condition reads `ω̃(inl a) = ε(a)` for
`a ∈ μ_n(F)`.

## Reading of the statement

- `IsKPCharacterLift` includes the irreducibility and genuineness of the representation of the
  cover and the irreducibility of the representation of `GL_r(F)`. Zou applies the relation to
  genuine essentially square-integrable `π̃`. In item 1 the representation `L` is irreducible and cuspidal, hence
  essentially square-integrable, so no square-integrability hypothesis is added there.
- In item 3 the representations `πs` and `π` live on `GL_{Δs.degree}(F)` and `GL_{Δ.degree}(F)`,
  while the covers are indexed by `R̃` and `m'R̃`. The statement composes `πs` and `π` with
  `GeneralLinear.reindex (finCongr h₁)` and `GeneralLinear.reindex (finCongr h₂)`, the
  isomorphisms of general linear groups that reindex matrices along the equalities of ranks.
  The hypotheses `h₁` and `h₂` follow from each other given `m' s = m`. They express Zou's
  choice of `ρ̃` on the cover of `GL_{r/m'}(F)`, where `r/m' = sR`.
- The hypothesis `hs : 0 < s` is needed to form the segment `Δs`. It always holds, since `s` is
  the order of an element of the finite group of characters of `μ_n(F)`.
- Zou notes that `s` divides `m`, so `m' = m/s` in item 3. The Lean statement does not assert
  the divisibility; item 3 quantifies over segments `Δt` with `m' s = m`.
- In item 3 the existence of the cosocle is part of the assertion. Zou's Lemma 3.15 defines
  `L(ρ̃, [a, b])_ω̃` for genuine characters `ω̃` that are compatible with the members of the
  segment in the sense of (2.5) ("Page 7 of 33"): the product of their central characters at
  the elements `s(λ I_{r_i})` agrees with `ω̃(s(λ I_r))` for `λ ∈ F^{×n}`. Proposition 3.16 (2)
  applies the lemma to every genuine `ω̃` satisfying (3.1) for `ω = ω_π`, and the statement
  asserts the existence for all of them.
- In the second conjunct the character `ω̃` is existentially quantified. Zou writes `ω̃` for the
  central character of `π̃`.

## The hypotheses on `F` and `n`

Zou assumes that `F` has characteristic zero from §3 on and that `μ_n(F)` has `n` elements.
Proposition 3.16 has no hypothesis relating `n` and the rank, and neither does this statement.

The proof of Proposition 3.16 uses Proposition 3.6, whose case of the full group is the Theorem
of §26 of Flicker and Kazhdan. Flicker and Kazhdan prove their results that depend on the trace
formula only when `(n, N) = 1`, with `N` the least common multiple of the composite integers at
most `r` (introduction, printed p. 54). The restriction comes from the transfer of orbital
integrals of unit elements (§12, Corollary, printed p. 68). Flicker's Appendix "On the transfer
sign of endo-lifting" (1996, printed pp. 520–522) explains how Waldspurger's theorem on the
endoscopic transfer of unit elements supplies this input in general. It yields the metaplectic
transfer and "consequently the metaplectic correspondence".

## What the statement does not include

- The value `s(ρ̃) = s/n` of the reducibility exponent of a cuspidal `ρ̃` lifting to
  `L(ρ, [a, a + s - 1])` (Zou, Proposition 3.14 (3), "Page 16 of 33").
- Standard Levi subgroups with more than one block, which Zou reaches through metaplectic tensor
  products.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  - §2.1, "Page 4 of 33": characteristic zero from §3 on.
  - §2.2, "Page 5 of 33": `|μ_n| = n`.
  - "Page 7 of 33": the compatibility condition (2.5) for the metaplectic tensor product.
  - §3.1, "Page 9 of 33": the characters `ω`, `ω̃` and relation (3.1); relation (3.2).
  - "Page 11 of 33": Proposition 3.6.
  - "Page 16 of 33": Proposition 3.14, the reducibility point `s(ρ̃)`.
  - "Page 17 of 33": the definition of `L(ρ, [a, b])`, Lemma 3.15 (the cosocles
    `L(ρ̃, [a, b])_ω̃`) and Proposition 3.16.
  - "Page 18 of 33" and "Page 19 of 33": the proof of Proposition 3.16.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. Introduction, printed p. 54:
  the restriction `(n, N) = 1`. §4, printed p. 60: the star map and its property `x* = s(xⁿ)`
  for diagonal `x`. §12, Corollary, printed p. 68: the restriction in the transfer of orbital
  integrals of unit elements. §26, printed pp. 95–96: the Theorem.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996), no. 2,
  507–526, doi:10.2140/pjm.1996.175.507. Source `flicker-1996-symmetric-square-unit-elements`.
  Appendix, "On the transfer sign of endo-lifting", printed pp. 520–522: Waldspurger's theorem
  supplies the endoscopic transfer of unit elements, and with it the metaplectic transfer and
  the metaplectic correspondence.
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023), 1041–1087. Definition 7.1 and Proposition 7.2, p. 1082: segments on the cover and
  their cosocles, as on the page of `KPSegmentRepresentation`.
