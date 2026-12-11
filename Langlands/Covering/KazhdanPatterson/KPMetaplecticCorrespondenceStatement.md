# The metaplectic correspondence for essentially square-integrable representations

`KPMetaplecticCorrespondenceStatement` states the theorem of Flicker and Kazhdan on
square-integrable representations (*Metaplectic correspondence*, §26, Theorem), in the form
Zou gives it as Proposition 3.6 of *Local metaplectic correspondence and applications* for
the full group `G_r = GL_r(F)`, that is, for the composition `β = (r)`. As in Zou's
proposition, the central characters are fixed: a character `ω` of `F^×` and a genuine character
`ω̃` of the centre of the cover, related by Zou's (3.1), `ω̃(s(zⁿ)) = ω(z)`. The relation (3.1)
forces `ω` to be trivial on `μ_n(F)` (see "The element `s(zⁿ)`" below). The statement is a
bijection between the essentially square-integrable classes with these two central
characters; it says nothing about classes with other central characters.

The relation "`π̃` lifts to `π`" is `IsKPCharacterLift`, Zou's character identity (3.2),
defined in the module `Langlands.Covering.KazhdanPatterson.KPCharacterLift`. Its star map is
`kpTwistedStarMap`, the star map of Flicker and Kazhdan corrected by a determinant factor on
the cover with twist `c`. The correction gives `x* = s(xⁿ)` for diagonal `x`, the property that
Flicker and Kazhdan require of the star map (§4, p. 60). Without it, (3.2) and (3.1) can be
incompatible: for `F = ℚ₃`, `n = 2`, `c = 1` and `r = 1`, the uncorrected map gives
`3* = −s(9)`. Then every lift of the trivial character would take the value `−1` at `s(9)`,
while (3.1) asks for `ω̃(s(9)) = 1`. The section "The star map of the twisted cover" of
`KPCharacterLift.md` explains the correction.

This file states the theorem and does not prove it.

## The data

- `F` is a nonarchimedean local field of characteristic zero (`CharZero F`). Zou assumes
  characteristic zero from §3 on (§2.1, "Page 4 of 33"). Flicker and Kazhdan prove the local
  theorem by embedding `F` as a completion of a global field (§26, proof of the Theorem).
- `n` is positive and `F` contains a primitive `n`-th root of unity (`hζ`), so `μ_n(F)` has
  `n` elements, as in Zou §2.2 ("Page 5 of 33"); `n` is nonzero in `F` (`hn`).
- `r` is positive. There is no further condition relating `n` and `r`; see "No condition
  relating `n` and `r`" below.
- The cover is the one used throughout the Kazhdan–Patterson modules, for example in
  `KPMultisegmentClassificationStatement`: `H` is the Hilbert symbol
  `KTheory.hilbertNormResiduePairing hζ` or its inverse, `K = steinbergKPCocycle hc ψ n hn hA H 0`
  for a coefficient map `ψ` on the kernel of the Steinberg projection that takes the value
  `H⁻¹ x y` on every Steinberg defect, and `G = K.pointwiseMul (determinantTwist H c)` is the
  factor set of the cover with twist `c`. `D` is local splitting data for the projection of
  `G` and supplies the topology of the cover; `ε` is a faithful character of `μ_n(F)`.
- `ω : Fˣ →* ℂˣ` is a character of the centre `Z(G_r) = F^× · 1_r`, and `ω̃` is a character of
  the centre of the cover. Two hypotheses relate them to `ε` and to each other:
  1. `ω̃` is genuine: `ω̃(inl a) = ε(a)` for every `a` in `μ_n(F)`;
  2. Zou's (3.1): `ω̃(s(zⁿ)) = ω(z)` for every `z` in `Fˣ`.

  Here `s(zⁿ)` is `scalarPowerLift G n z`, the section of the factor set `G` at the scalar
  matrix `zⁿ · 1_r`, and `scalarPowerLift_mem_center` places it in the centre.

### The element `s(zⁿ)`

Zou writes `s` for the section of the cover whose factor set is the Kazhdan–Patterson cocycle
`σ^(c)` (§2.2, "Page 5 of 33"). The element `s(zⁿ)` depends only on the factor set on the
diagonal torus. If two sections of isomorphic covers have factor sets that agree on the
torus, then on the torus they differ by a homomorphism into `μ_n(F)`. Such a homomorphism is
trivial at `zⁿ · 1_r = (z · 1_r)ⁿ`.

For `K`, `steinbergKPCocycle_diagonal` evaluates the factor set on diagonal matrices as
`torusPairing H 0`, using the skew symmetry of `H⁻¹`, which holds for the Hilbert symbol.
`determinantTwist_apply` contributes the factor `H(det t, det u)^c`. The factor set of `G` on
the torus is therefore `torusPairing H c`. By the module `Langlands.Covering.KazhdanPatterson.Torus`,
this is the Kazhdan–Patterson cocycle on the diagonal torus with its `c`-twist.

For `z` in `μ_n(F)`, `zⁿ = 1` and the section of the normalized factor set is `1` at the
identity. So hypothesis 2 forces `ω` to be trivial on `μ_n(F)`. This is Zou's remark that such
an `ω̃` exists only if `ω|_{μ_n} = 1` (§3.1, "Page 9 of 33"). Zou's set `Sqrt^(n)_ω(G_β)` of
representations whose central character is trivial on `∏ μ_n` ("Page 10 of 33") is therefore
`Sqrt_ω(G_r)` for `β = (r)`.

## The two classes of representations

- On `GL_r(F)`: representations `π` of `GL_r(F)` on a complex vector space `W : Type` that are
  irreducible (`Representation.IsIrreducible`) and essentially square-integrable
  (`JacquetLanglands.IsEssentiallySquareIntegrable`: for some real `s` the twist by `|det|^{-s}`
  is admissible, has a unitary central character and square-integrable matrix coefficients on
  `GL_r(F)/Z` for every Haar measure), with central character `ω`
  (`HasScalarCharacter π GeneralLinear.scalar ω`).
- On the cover: objects `L` of `KPGenuineSmoothRep G D.topology ε`, the smooth representations
  on which `inl a` acts by `ε(a)`, that satisfy three conditions:
  - irreducibility (`SmoothRep.IsIrreducible`);
  - essential square-integrability `SmoothRep.IsEssentiallySquareIntegrableModuloCenter μ`
    (some smooth character twist has square-integrable coefficients modulo the centre) for
    every Haar measure `μ` on the quotient of the cover by its centre, with its Borel
    σ-algebra;
  - central character `ω̃` (`HasScalarCharacter` along the inclusion of the centre).

These are Zou's `Sqrt_ω(G_r)` and `Sqrt_ω̃(G̃_r)` (§2.1, "Page 4 of 33"): irreducible
essentially square-integrable representations with the given central character. The carriers
lie in `Type`, the universe of `F` in `IsKPCharacterLift`.

## The assertion

1. For every `π` in the first class, some `L` in the second class lifts to `π`
   (`IsKPCharacterLift hn K H c D ε L.obj.representation π`). Any two members of the second
   class that lift to `π` are isomorphic in `KPGenuineSmoothRep`.
2. For every `L` in the second class, some `π` in the first class satisfies
   `IsKPCharacterLift hn K H c D ε L.obj.representation π`. Any two members of the first class
   with this property are equivalent (`Representation.Equiv`).

`IsKPCharacterLift` already contains the irreducibility of both representations, the genuine
action of `μ_n(F)` on `π̃`, the admissibility needed for the character values, and identity
(3.2) at every `x` with `xⁿ` regular semisimple. Uniqueness is among representations with
the fixed central characters `ω̃` and `ω`, as in Zou's Proposition 3.6.
Definition 3.7 ("Page 12 of 33") calls the resulting injection `Sqrt_ω̃(G̃_r) → Sqrt_ω(G_r)`
the metaplectic correspondence. Its image is all of `Sqrt^(n)_ω(G_r)`, which is
`Sqrt_ω(G_r)` here.

## No condition relating `n` and `r`

Zou's Proposition 3.6 has no hypothesis relating `n` and `r`, and neither does this statement.

Flicker and Kazhdan state in their introduction (printed p. 54) that their results depending
on the trace formula are proven only when `(n, N) = 1`, where `N` is the least common multiple
of the composite integers at most `r`. The restriction comes from the transfer of orbital
integrals of unit elements: Corollary (12) (printed p. 68) deduces it from Assertion
`(F'', F', r'')` when `(n, N) = 1`.

Flicker's later paper explains how this input is supplied in general (Appendix, printed
pp. 520–522). Kazhdan and Patterson (1986, Theorem 5.2) and Flicker and Kazhdan (§12) reduce
the metaplectic transfer of the unit elements to the endoscopic transfer of unit elements for
`GL(r', E)` and `GL(n', F)`. Waldspurger proved that endoscopic transfer by local methods,
under a restriction on ramification that the Appendix removes by the global technique of
Flicker and Kazhdan's Theorem 19. The Appendix then derives the endoscopic and metaplectic transfers of general test functions, and
"consequently the metaplectic correspondence". It also corrects the sign in the endoscopic
transfer used by Kazhdan–Patterson and by Flicker–Kazhdan; that sign is part of the proof of the
transfer, not of the star map or of the relation (3.2).

## What the statement does not include

- Standard Levi subgroups `G_β` with `k > 1` blocks, which Zou reaches through the metaplectic
  tensor product (Proposition 3.4).
- The correspondence for tempered or general admissible representations, and its
  compatibility with induction (Flicker and Kazhdan's introduction, printed p. 54).
- The existence of `ω̃` for a given `ω`, which here is a hypothesis.

## Sources and provenance

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. Introduction, printed
  p. 54: the restriction `(n, N) = 1` with `N` the least common multiple of the composite
  integers at most `r`, and the central character relation `ω(z) = ω̃(s(zⁿ))`. §4, printed
  p. 60: the star map and its property `x* = s(xⁿ)` for diagonal `x`. §12, Corollary, printed
  p. 68: the restriction in the transfer of orbital integrals of unit elements. §26, printed
  pp. 95–96: the definition of lifting by the character relation (26.1) and the Theorem that it
  defines a bijection between square-integrable representations, with its proof through a
  global field.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996), no. 2,
  507–526, doi:10.2140/pjm.1996.175.507. Source `flicker-1996-symmetric-square-unit-elements`.
  Appendix, "On the transfer sign of endo-lifting", printed pp. 520–522: the reduction of the
  metaplectic transfer of unit elements to the endoscopic one, Waldspurger's theorem, and its
  consequence for the metaplectic correspondence.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  - §2.1, "Page 4 of 33": characteristic zero from §3 on; the sets `Sqrt(G)` and `Sqrt_ω(G)`.
  - §2.2, "Page 5 of 33": `|μ_n| = n`; the section `s`; the covers `σ^(c)`.
  - §3.1, "Page 9 of 33": the characters `ω`, `ω̃` and relation (3.1).
  - "Page 10 of 33": `Sqrt^(n)_ω(G_β)`.
  - "Page 11 of 33": Proposition 3.6 and the start of its proof, which cites Flicker and
    Kazhdan for `k = 1`.
  - "Page 12 of 33": Definition 3.7.
