# Existence of the metaplectic descent for unitary central characters

`KPSquareIntegrableDescentExistenceStatement` gives existence in the direction from
the Kazhdan–Patterson cover to `GL_r(F)`. It is the existence clause of the second
assertion of `KPMetaplecticCorrespondenceStatement` with a unitary central character
on `GL_r(F)`. [Full correspondence](KPMetaplecticCorrespondenceStatement.md)

## Data

Let `F : Type` be a nonarchimedean local field of characteristic zero, let `r` and `n`
be positive, and suppose `F` contains a primitive `n`-th root of unity. Take `H` to be
the `n`-th Hilbert symbol or its inverse. The supplied kernel centrality `hc` and
coefficient map `ψ`, with `ψ` equal to `H⁻¹` on Steinberg defects, give
`K = steinbergKPCocycle hc ψ n hn hA H 0`. The cover has cocycle
`G = K.pointwiseMul (determinantTwist H c)` for `c : ℤ` and topology from
the local splitting data `D`.

Fix a faithful character `ε` of `μ_n(F)`, a character `ω` of `Fˣ` with `‖ω(z)‖ = 1`
for every `z : Fˣ`, and a character `ω̃` of the cover centre. Require
`ω̃(inl a) = ε(a)` for every `a : μ_n(F)` and `ω̃(s(zⁿ)) = ω(z)` for every `z : Fˣ`.
The latter is Zou's (3.1), with `s(zⁿ) = scalarPowerLift G n z`.

## Assertion

Let `L` be an object of `KPGenuineSmoothRep.{0, 0} G D.topology ε` that is irreducible,
has central character `ω̃` along the inclusion of the centre, and satisfies
`L.obj.IsEssentiallySquareIntegrableModuloCenter μ` for every Haar measure `μ` on the
Borel quotient of the cover by its centre. There exist a complex vector space
`W : Type` and a representation `π` of `GL_r(F)` on `W` such that `π.IsIrreducible`,
`JacquetLanglands.IsEssentiallySquareIntegrable π` and
`HasScalarCharacter π GeneralLinear.scalar ω`. The representation `π` satisfies
`IsKPCharacterLift hn K H c D ε L.obj.representation π`, the character relation of
Zou's (3.2). [Character lift](KPCharacterLift.md)

## Relation to the sources

The genuine central character `ω̃` is unitary when `ω` is unitary. Indeed, any central
element of the cover lies over a scalar `a`, and its `n`-th power differs from `s(aⁿ)`
by an element of `μ_n(F)` whose value under `ε` has absolute value one.

For the cover square-integrability predicate, the absolute value of a witnessing
smooth twist character descends through the finite kernel. On `GL_r(F)` this
positive character factors through the determinant. The initial and twisted
central characters are unitary, so it is trivial at determinants `a^(nr)` of the
central scalar power lifts. It is then trivial on all determinants, and the
matrix-coefficient norms have the same square-integrability as before twisting.

The remarks following the proof in Flicker–Kazhdan §26 give the reverse existence
direction, via Lemma 20 with a test function matching a pseudo-coefficient, or via
the elliptic character pairing. The positive-rank scope and normalization follow
Zou's Proposition 3.6 for `β = (r)`. Flicker's later Appendix explains the general
transfer input to the original trace argument.

## Sources

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64
  (1986), 53–110. Literature ID `flicker-kazhdan-1986-metaplectic-correspondence`,
  SHA-256 `483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
  §6, p. 60, for the unitary central characters. §13, p. 69, for square-integrability.
  §§25–26, pp. 95–96, for Proposition 25, the lifting relation (26.1), and the reverse
  existence direction in the remarks after the proof of the theorem.
  [Article](https://www.numdam.org/item/PMIHES_1986__64__53_0/)
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023),
  article 43. Literature ID `zou-2023-local-metaplectic-correspondence`,
  SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
  §3.1, “Page 9 of 33,” for (3.1) and (3.2), and Proposition 3.6, “Page 11 of 33.”
  The rank-one case is included in the comparison following Proposition 3.9,
  “Pages 12–13 of 33.” [Article](https://doi.org/10.1007/s00209-023-03368-6)
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996),
  507–526. Literature ID `flicker-1996-symmetric-square-unit-elements`,
  SHA-256 `87b98ac68777f1e675b8ed898ccef004728ae7b0cb810a0b46d7d0acf4e18662`.
  Appendix, pp. 520–522, for the transfer input in general.
  [Article](https://doi.org/10.2140/pjm.1996.175.507)
