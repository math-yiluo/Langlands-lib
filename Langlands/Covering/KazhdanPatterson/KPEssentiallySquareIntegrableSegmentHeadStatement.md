# Essentially square-integrable genuine representations are segment cosocles

The module `Langlands.Covering.KazhdanPatterson.KPEssentiallySquareIntegrableSegmentHeadStatement`
states the proposition `KPEssentiallySquareIntegrableSegmentHeadStatement`: every genuine
irreducible essentially square-integrable representation of a Kazhdan–Patterson cover `G̃_r` of
`GL_r(F)`, `r > 0`, is the cosocle `L(Δ)_ω̃` of the product attached to a segment `Δ` of a
genuine irreducible cuspidal representation. This is the last sentence of Proposition 3.16 of
Zou, *Local metaplectic correspondence and applications*, without the description of the lift
to `GL_r(F)`. This file states the proposition and does not prove it.

## The data

The binders are those of `KPMultisegmentClassificationStatement` and
`KPTemperedClassificationStatement`.

- `F` is a nonarchimedean local field of characteristic zero, `n` is positive, `F` contains a
  primitive `n`-th root of unity (`hζ`) and `n` is nonzero in `F` (`hn`).
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse,
  `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` for coefficient maps `ψ s` that take the
  value `H⁻¹ x y` on every Steinberg defect, and `G s = (K s).pointwiseMul (determinantTwist H c)`
  is the factor set of the cover `G̃_s` of `GL_s(F)` with twist `c`. `D s` is local splitting
  data for the projection of `G s` and supplies the topology of `G̃_s`; `ε` is a faithful
  character of `μ_n(F)`.
- `L : KPGenuineSmoothRep (G r) (D r).topology ε` is a genuine smooth representation of `G̃_r`.

## The assertion

Suppose `r > 0`, `L` is irreducible and, for every Haar measure `μ` on the quotient of `G̃_r` by
its centre with its Borel σ-algebra, `L.obj.IsEssentiallySquareIntegrableModuloCenter μ` (module
`Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability`): the twist of `L` by
some homomorphism `G̃_r → ℂˣ` with open kernel is square-integrable modulo the centre. Then there
are

- a segment `Δ : KPCuspidalSegment hn hA K H c D ε`, that is, a segment `[a, b]_ρ̃` built on a
  genuine irreducible cuspidal representation `ρ̃` (module
  `Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation`),
- a character `ω` of the centre of `G̃_{deg Δ}`, and
- a genuine representation `L'` of `G̃_{deg Δ}` with `IsKPSegmentHead hn hA K H c D ε Δ.val ω L'`,
  that is, `L'` is the cosocle `L(Δ)_ω` of the product of the segment `Δ` with central data `ω`,

such that the pairs `(deg Δ, [L'])` and `(r, [L])` are equal as elements of the sigma type of
isomorphism classes of genuine representations over all ranks. So `deg Δ = r`, and `L'` is
isomorphic to `L` once the ranks are identified.

## Relation to the source and to other statements

Zou states the result in the last sentence of the proof of Proposition 3.16 ("Page 18 of 33"):
any `π̃ ∈ Sqrt_ω̃(G̃_r)` equals `L(ρ̃, [0, m' − 1])_ω̃` for a cuspidal `ρ̃`. Zou derives it from the
metaplectic correspondence (Propositions 3.6 and 3.14 of the same paper). The statement here
asks for no particular normalization of the segment: `Δ` may start at any exponent. With the
normalization `start = 0` and together with the correspondence, it is the last clause of
`KPSegmentHeadCorrespondenceStatement`.

For `GL_r(F)` the same description of the essentially square-integrable representations is
Zelevinsky's Theorem 9.3 (*Induced representations of reductive p-adic groups II*); the converse
direction, that each `L(Δ)` is essentially square-integrable, is
`KPSegmentEssentialSquareIntegrabilityStatement` for the covers.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  Proposition 3.16 and the end of its proof, "Page 18 of 33".
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ÉNS 13 (1980), 165–210: Theorem 9.3.
