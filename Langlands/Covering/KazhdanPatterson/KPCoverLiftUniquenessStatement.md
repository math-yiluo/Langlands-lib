# A genuine representation is determined by its central character and its lift

`KPCoverLiftUniquenessStatement` states Remark 3.2 of Zou, *Local metaplectic correspondence and
applications*, for the full group `GL_r(F)`, `r > 0`: two genuine representations of the
Kazhdan–Patterson cover `G̃` of `GL_r(F)` that have the same central character and lift to the
same representation of `GL_r(F)` are isomorphic. "Lifts" is the character relation
`IsKPCharacterLift` of the module `Langlands.Covering.KazhdanPatterson.KPCharacterLift`.

This file states the result and does not prove it.

## The data

The setting is that of `KPMetaplecticCorrespondenceStatement`:

- `F` is a nonarchimedean local field of characteristic zero; `n` is positive, `F` contains a
  primitive `n`-th root of unity (`hζ`) and `n` is nonzero in `F` (`hn`).
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse,
  `K = steinbergKPCocycle hc ψ n hn hA H 0` for a coefficient map `ψ` that takes the value
  `H⁻¹ x y` on every Steinberg defect, and `G = K.pointwiseMul (determinantTwist H c)` is the
  factor set of the cover `G̃` of `GL_r(F)` with twist `c`. `D` is local splitting data for the
  projection of `G` and supplies the topology of `G̃`; `ε` is a faithful character of `μ_n(F)`.
- `ωt` is a character of the centre of `G̃`.
- `L` and `L'` are genuine smooth representations of `G̃` (`KPGenuineSmoothRep G D.topology ε`),
  and `π` is a complex representation of `GL_r(F)` on `W`.

## The assertion

If the centre of `G̃` acts on both `L` and `L'` through `ωt` (`HasScalarCharacter`) and both
`L` and `L'` lift to `π` (`IsKPCharacterLift hn K H c D ε`), then `L` and `L'` are isomorphic.
`IsKPCharacterLift` includes the irreducibility and admissibility of `L`, `L'` and `π`.

## Relation to the source

Zou's Remark 3.2: by Flicker and Kazhdan, Proposition 3, the Harish-Chandra character of a
genuine irreducible admissible `π̃` is supported on `Z(G̃) · ⋃_T T̃^{(n)}`, the union over the
maximal tori `T` of `GL_r(F)` with `T^{(n)} = {xⁿ | x ∈ T}`. So once the restriction of `π̃` to
`Z(G̃)` is known, the relation (3.2) determines the character of `π̃` from that of `π`, and by the
linear independence of the characters of irreducible admissible representations it determines
`π̃` itself. The statement fixes the restriction to `Z(G̃)` through the common central character
`ωt`.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  §3.1, "Page 9 of 33" and "Page 10 of 33": the relation (3.2) and Remark 3.2; §3.5,
  "Page 19 of 33": the uniqueness step of the proof of Proposition 3.20, which cites Remark 3.2.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`: Proposition 3, as cited by
  Zou.
