# Existence of the metaplectic lift for unitary central characters

`KPSquareIntegrableLiftExistenceStatement` gives existence in the direction from `GL_r(F)`
to its Kazhdan–Patterson cover. It is the existence clause of the first assertion of
`KPMetaplecticCorrespondenceStatement` with a unitary central character on `GL_r(F)`.
[Full correspondence](KPMetaplecticCorrespondenceStatement.md)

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

For every complex vector space `W : Type` and representation `π` of `GL_r(F)` on `W`,
assume `π.IsIrreducible`, `JacquetLanglands.IsEssentiallySquareIntegrable π` and
`HasScalarCharacter π GeneralLinear.scalar ω`. Then some `L` in
`KPGenuineSmoothRep.{0, 0} G D.topology ε` is irreducible, has central character `ω̃`
along the inclusion of the centre, and satisfies
`L.obj.IsEssentiallySquareIntegrableModuloCenter μ` for every Haar measure `μ` on the
Borel quotient of the cover by its centre. It satisfies
`IsKPCharacterLift hn K H c D ε L.obj.representation π`, the character relation of
Zou's (3.2). [Character lift](KPCharacterLift.md)

## Relation to the sources

Flicker and Kazhdan work with unitary central characters in §6 and square-integrable
representations in §13. On `GL_r(F)`, the real determinant twist in the essential
square-integrability predicate has absolute value one on the centre when both central
characters are unitary. Since it is a real power of `|det|` and scalar determinants
have nontrivial absolute value, its exponent is zero. The forward existence argument
in §26 uses Lemma 20 and the trace comparison (20.1) with Proposition 25.

The positive-rank scope and normalization are those of Zou's Proposition 3.6 for
`β = (r)`. The original trace argument uses the coprimality condition from the
introduction and §12 of Flicker–Kazhdan. Flicker's later Appendix explains how to
obtain the transfer of unit elements in general.

## Sources

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64
  (1986), 53–110. Literature ID `flicker-kazhdan-1986-metaplectic-correspondence`,
  SHA-256 `483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
  Introduction, p. 54, and §12, p. 68, for the original coprimality condition.
  §6, p. 60, for the unitary central characters. §13, p. 69, for square-integrability.
  §§25–26, pp. 95–96, for the comparison, lifting relation (26.1), and forward existence.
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
