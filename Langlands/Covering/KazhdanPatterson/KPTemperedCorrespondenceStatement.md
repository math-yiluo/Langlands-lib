# The metaplectic correspondence for essentially tempered representations

`KPTemperedCorrespondenceStatement` states Proposition 3.20 of Zou, *Local metaplectic
correspondence and applications*, for the full group `G_r = GL_r(F)`, that is, for the
composition `β = (r)`. The central characters are fixed: a character `ω` of `F^×` and a genuine
character `ω̃` of the centre of the Kazhdan–Patterson cover, related by Zou's (3.1),
`ω̃(s(zⁿ)) = ω(z)`. The proposition says that every metic irreducible essentially tempered
representation of `GL_r(F)` with central character `ω` is the lift of exactly one genuine
irreducible essentially tempered representation with central character `ω̃`, and that every
such genuine representation lifts to some metic one.

The relation "`π̃` lifts to `π`" is `IsKPCharacterLift`, Zou's character identity (3.2),
defined in the module `Langlands.Covering.KazhdanPatterson.KPCharacterLift`. Its star map is
`kpTwistedStarMap`, the star map of Flicker and Kazhdan corrected by a determinant factor on
the cover with twist `c`, so that `x* = s(xⁿ)` for diagonal `x` (Flicker–Kazhdan, §4, p. 60).
The section "The star map of the twisted cover" of `KPCharacterLift.md` explains the correction.

This file states the proposition and does not prove it.

## The data

- `F` is a nonarchimedean local field of characteristic zero (`CharZero F`). Zou assumes
  characteristic zero from §3 on (§2.1, "Page 4 of 33").
- `n` is positive and `F` contains a primitive `n`-th root of unity (`hζ`), so `μ_n(F)` has
  `n` elements, as in Zou §2.2 ("Page 5 of 33"); `n` is nonzero in `F` (`hn`).
- `r` is positive. There is no condition relating `n` and `r`; see "No condition relating `n`
  and `r`" below.
- The cover is the one used throughout the Kazhdan–Patterson modules, for example in
  `KPMultisegmentClassificationStatement`: `H` is the Hilbert symbol
  `KTheory.hilbertNormResiduePairing hζ` or its inverse, `K = steinbergKPCocycle hc ψ n hn hA H 0`
  for a coefficient map `ψ` on the kernel of the Steinberg projection that takes the value
  `H⁻¹ x y` on every Steinberg defect, and `G = K.pointwiseMul (determinantTwist H c)` is the
  factor set of the cover with twist `c`. `D` is local splitting data for the projection of
  `G` and supplies the topology of the cover; `ε` is a faithful character of `μ_n(F)`.
- `ω : Fˣ →* ℂˣ` is a character of the centre `F^× · 1_r` of `GL_r(F)`, and `ω̃` is a character
  of the centre of the cover. Two hypotheses relate them to `ε` and to each other:
  1. `ω̃` is genuine: `ω̃(inl a) = ε(a)` for every `a` in `μ_n(F)`;
  2. Zou's (3.1): `ω̃(s(zⁿ)) = ω(z)` for every `z` in `Fˣ`.

  The element `s(zⁿ)` is `scalarPowerLift G n z`, the value of the cocycle section on the
  scalar matrix `zⁿ`. The lemma `scalarPowerLift_mem_center` gives its centrality because
  `μ_n(F)` has exponent dividing `n`. For `z` in `μ_n(F)`, `zⁿ = 1` and the section of the
  normalized factor set is `1` there, so hypothesis 2 forces `ω` to be trivial on `μ_n(F)`.
- `T = LocalFieldData.ofInstances F` is `F` with its own topology, valuation and local-field
  structure, the topological data of the packaged field `AllFieldBZ.LocalFieldPackage.ofField F`.
  It supplies the normalized parabolic induction of `GL`.

## The two classes of representations

**On `GL_r(F)`** (`LinearTempered`): representations `π` of `GL_r(F)` on a complex vector
space `W : Type` such that

- `π` is irreducible (`Representation.IsIrreducible`);
- `π` is essentially tempered modulo the centre for every Haar measure `μ` on
  `GL_r(F)/Z` with its Borel σ-algebra:
  `IsEssentiallyTemperedModCenter (JacquetLanglands.determinantNorm F r) π μ`. This asks for a
  real `s` such that the twist of `π` by `|det|^{-s}` is admissible, has a unitary central
  character and has matrix coefficients whose absolute values lie in `L^{2+ε}(GL_r(F)/Z)` for
  every `ε > 0` (module `Langlands.Representation.Classification.Tempered`);
- `π` has central character `ω` (`HasScalarCharacter π GeneralLinear.scalar ω`);
- `π` is metic (`IsMetic`): for some composition `B` of `r` with blocks `r_1, …, r_l` there are
  representations `ρ_i` of `GL_{r_i}(F)` that are irreducible and essentially
  square-integrable (`JacquetLanglands.IsEssentiallySquareIntegrable`), with central characters
  `ω_{ρ_i}` trivial on `μ_n(F)`, such that `π` is equivalent to `ρ_1 × ⋯ × ρ_l`. The product is
  `T.normalizedProductInduced B ρ`, the normalized parabolic induction from the standard upper
  block parabolic subgroup of `B` of the tensor product of the `ρ_i`.

This is Zou's `Temp^(n)_ω(G_r)` ("Page 19 of 33"): Zou calls `π = ρ_1 × ⋯ × ρ_l` in `Temp(G_r)`
with `ρ_i ∈ Sqrt(G_{r_i})` metic if each `ω_{ρ_i}` is trivial on `μ_n`. Every irreducible
essentially tempered representation of `GL_r(F)` has this product form for some essentially
square-integrable `ρ_i`, so the predicate only adds the condition on their central characters.

**On the cover** (`CoverTempered`): objects `L` of `KPGenuineSmoothRep G D.topology ε`, the
smooth representations on which `inl a` acts by `ε(a)`, such that

- `L` is irreducible (`SmoothRep.IsIrreducible`);
- `L` is essentially tempered modulo the centre for every Haar measure `μ` on the quotient of
  the cover by its centre, with its Borel σ-algebra:
  `IsEssentiallyTemperedModCenter ((JacquetLanglands.determinantNorm F r).comp (projection G))`.
  The twisting character is `|det|` pulled back along the projection of the cover to
  `GL_r(F)`;
- `L` has central character `ω̃` (`HasScalarCharacter` along the inclusion of the centre).

This is Zou's `Temp_ω̃(G̃_r)`: irreducible essentially tempered genuine representations with
central character `ω̃` (§2.1, "Page 4 of 33"). Only powers of `|det|` are used as twisting
characters on both sides. A positive real character of the cover is trivial on the finite
group `μ_n(F)`, so it factors through `GL_r(F)`. A continuous positive real character of
`GL_r(F)` is trivial on the commutator subgroup `SL_r(F)` and on the compact subgroup
`O_F^×` of `F^×`, so it is a real power of `|det|`.

The carriers lie in `Type`, the universe of `F` in `IsKPCharacterLift`.

## The assertion

1. For every `π` in the first class, some `L` in the second class lifts to `π`
   (`IsKPCharacterLift hn K H c D ε L.obj.representation π`). Any two members of the second
   class that lift to `π` are isomorphic in `KPGenuineSmoothRep`.
2. For every `L` in the second class, some `π` in the first class satisfies
   `IsKPCharacterLift hn K H c D ε L.obj.representation π`.

Part 2 asserts no uniqueness. Zou remarks after the proof ("Page 19 of 33") that it is unclear
whether the lift `π` of a given `π̃` is unique, so that no map `MC` on tempered representations
is claimed.

`IsKPCharacterLift` already contains the irreducibility of both representations, the genuine
action of `μ_n(F)` on `π̃`, the admissibility needed for the character values, and identity
(3.2) at every `x` with `xⁿ` regular semisimple.

## No condition relating `n` and `r`

Zou's Proposition 3.20 has no hypothesis relating `n` and `r`, and neither does this statement.
Its proof uses Proposition 3.6, whose case of the full group is the Theorem of §26 of Flicker and
Kazhdan. Flicker and Kazhdan state in their introduction (printed p. 54) that their results
depending on the trace formula are proven only when `(n, N) = 1`, where `N` is the least common
multiple of the composite integers at most `r`. The restriction comes from the transfer of
orbital integrals of unit elements (§12, Corollary, printed p. 68). Flicker's Appendix "On the
transfer sign of endo-lifting" (1996, printed pp. 520–522) explains how Waldspurger's theorem on
the endoscopic transfer of unit elements supplies this input in general, and with it the
metaplectic transfer and "consequently the metaplectic correspondence".

## What the statement does not include

- Standard Levi subgroups `G_β` with `k > 1` blocks, which Zou treats through the metaplectic
  tensor product (Proposition 3.4).
- The description of genuine tempered representations as products
  `(π̃_1 × ⋯ × π̃_k)_ω̃` of square-integrable ones (Zou, Proposition 3.17), which the proof uses.
- The existence of `ω̃` for a given `ω`, which here is a hypothesis.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  - §2.1, "Page 4 of 33": characteristic zero from §3 on; the sets `Temp(G)`, `Sqrt(G)` and
    `Temp_ω(G)`.
  - §2.2, "Page 5 of 33": `|μ_n| = n`; the section `s`; the covers `σ^(c)`.
  - §3.1, "Page 9 of 33": the characters `ω`, `ω̃` and relation (3.1); relation (3.2).
  - "Page 11 of 33": Proposition 3.6.
  - §3.5, "Page 18 of 33" and "Page 19 of 33": Proposition 3.17, the definition of metic
    representations and of `Temp^(n)_ω(G_β)`, Proposition 3.20 and its proof, and the remark
    on the uniqueness of `π`.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. Introduction, printed
  p. 54: the restriction `(n, N) = 1`. §4, printed p. 60: the star map and its property
  `x* = s(xⁿ)` for diagonal `x`. §12, Corollary, printed p. 68: the restriction in the transfer
  of orbital integrals of unit elements. §26, printed pp. 95–96: the Theorem.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996), no. 2,
  507–526, doi:10.2140/pjm.1996.175.507. Source `flicker-1996-symmetric-square-unit-elements`.
  Appendix, "On the transfer sign of endo-lifting", printed pp. 520–522: Waldspurger's theorem
  supplies the endoscopic transfer of unit elements, and with it the metaplectic transfer and
  the metaplectic correspondence.
