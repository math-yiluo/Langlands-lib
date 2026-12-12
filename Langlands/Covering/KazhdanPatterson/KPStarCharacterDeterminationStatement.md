# Determination of genuine representations by their character values at `x*`

`KPStarCharacterDeterminationStatement` asserts that a genuine irreducible admissible
representation with fixed central character is determined by its character values at
the star lifts of regular semisimple `n`-th powers.

## Data

Let `F : Type` be a nonarchimedean local field of characteristic zero, let `r` and `n`
be positive, and suppose `F` contains a primitive `n`-th root of unity. Take `H` to be
the `n`-th Hilbert symbol or its inverse. The supplied kernel centrality `hc` and
coefficient map `ψ`, with `ψ` equal to `H⁻¹` on Steinberg defects, give
`K = steinbergKPCocycle hc ψ n hn hA H 0`. The cover has cocycle
`G = K.pointwiseMul (determinantTwist H c)` for `c : ℤ` and topology from
the local splitting data `D`.

Fix a faithful character `ε` of `μ_n(F)` and a character `ω̃` of the cover centre.
The criterion allows any common central character of the two genuine representations.
The topological group, Hausdorff, locally compact, and totally disconnected instances
used to define the character values are the ones used by `IsKPCharacterLift`.
[Character lift](KPCharacterLift.md)

## Assertion

Let `L` and `L'` in `KPGenuineSmoothRep.{0, 0} G D.topology ε` be irreducible and have
central character `ω̃` along the inclusion of the centre. Take admissibility witnesses
`hL` and `hL'` for their underlying representations. Suppose that for each `x : GL_r(F)`
with `JacquetLanglands.IsRegularSemisimple (x ^ n)` there exists `a : ℂ` such that both
representations have character value `a` at `x* = kpTwistedStarMap hn K H c x`, in the
sense of `JacquetLanglands.HasCharacterValue`. This predicate expresses the local
value of the trace distribution for every Borel Haar measure. Then `Nonempty (L ≅ L')`.

## Relation to the correspondence

Flicker and Kazhdan's commutator criterion in §3 gives the vanishing remark in §26.
On the regular semisimple locus a genuine character can be nonzero only at elements
whose projection has the form `p(z) xⁿ` with `z` central in the cover. At such an
element, the lift differs from `z x*` by an element `ζ` of the kernel, so its character
value is `ε(ζ) ω̃(z)` times the value at `x*`. This determines the character on the
regular locus, and local integrability and linear independence of irreducible
characters give determination up to isomorphism.

In the first assertion of `KPMetaplecticCorrespondenceStatement`, two genuine
representations lifting to the same `π` have the same right side in (3.2). The
discriminant factor `Δ(xⁿ)` is nonzero for the elements tested, so the two
character values at `x*` agree. The criterion supplies the resulting cover-side
uniqueness. [Full correspondence](KPMetaplecticCorrespondenceStatement.md)

## Sources

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64
  (1986), 53–110. Literature ID `flicker-kazhdan-1986-metaplectic-correspondence`,
  SHA-256 `483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
  §3, pp. 59–60, for the commutator criterion. §13, pp. 68–69, for local character
  regularity and the square-integrable setting. §§25–26, pp. 95–96, especially the
  vanishing remark after the definition of lifting and the uniqueness argument at
  the end of §26's theorem on p. 96. [Article](https://www.numdam.org/item/PMIHES_1986__64__53_0/)
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023),
  article 43. Literature ID `zou-2023-local-metaplectic-correspondence`,
  SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
  §2.1, “Page 4 of 33,” for determination by the character, Remark 3.2,
  “Page 10 of 33,” for its support, and Proposition 3.6, “Page 11 of 33,”
  for the application to the correspondence. [Article](https://doi.org/10.1007/s00209-023-03368-6)
