# Uniqueness on `GL_r(F)` for unitary central characters

`KPCharacterLiftLinearUniquenessStatement` gives the uniqueness clause of the
second assertion of `KPMetaplecticCorrespondenceStatement` with a unitary central
character on `GL_r(F)`. [Full correspondence](KPMetaplecticCorrespondenceStatement.md)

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

Let `L` in `KPGenuineSmoothRep.{0, 0} G D.topology ε` be irreducible with central
character `ω̃` along the inclusion of the centre and satisfy
`L.obj.IsEssentiallySquareIntegrableModuloCenter μ` for every Haar measure `μ` on
the Borel quotient of the cover by its centre. Let `π` and `π'` be representations
of `GL_r(F)` on complex vector spaces `W : Type` and `W' : Type`. Each is irreducible,
essentially square-integrable in the sense of `JacquetLanglands.IsEssentiallySquareIntegrable`,
and has scalar central character `ω`. If both
`IsKPCharacterLift hn K H c D ε L.obj.representation π` and
`IsKPCharacterLift hn K H c D ε L.obj.representation π'` hold, then
`Nonempty (π.Equiv π')`. [Character lift](KPCharacterLift.md)

## Relation to the sources

Flicker and Kazhdan give uniqueness at the end of their §26 theorem. In Zou's
formulation, (3.1) implies that `ω` is trivial on `μ_n(F)`. On the elliptic
regular set with `xⁿ` elliptic regular, every root `t` tested in (3.2) is a scalar
root-of-unity multiple of `x`. Zou's Remark 3.3 reduces the root sum there to a
nonzero multiple of the linear character value at `x`. These `x` are dense in
the elliptic locus, where character values determine essentially square-integrable
representations. Proposition 3.6 for `β = (r)` gives the full-group uniqueness.

## Sources

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64
  (1986), 53–110. Literature ID `flicker-kazhdan-1986-metaplectic-correspondence`,
  SHA-256 `483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
  §6, p. 60, and §13, p. 69, for unitary central characters and square-integrability.
  §§25–26, pp. 95–96, for the elliptic pairing, lifting relation and uniqueness.
  [Article](https://www.numdam.org/item/PMIHES_1986__64__53_0/)
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023),
  article 43. Literature ID `zou-2023-local-metaplectic-correspondence`,
  SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
  §2.1, “Page 4 of 33,” for elliptic character determination, §3.1, “Page 9 of 33,”
  for (3.1) and (3.2), Remark 3.3, “Page 10 of 33,” and Proposition 3.6,
  “Page 11 of 33.” [Article](https://doi.org/10.1007/s00209-023-03368-6)
