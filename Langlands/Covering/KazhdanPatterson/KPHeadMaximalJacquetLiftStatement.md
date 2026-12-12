# Maximal Jacquet modules of lifts of essentially square-integrable representations

`KPHeadMaximalJacquetLiftStatement` describes the normalized Jacquet modules, along the maximal
standard parabolic subgroups `P_{(l, r - l)}`, of a genuine essentially square-integrable
representation `π̃` of the Kazhdan–Patterson cover of `GL_r(F)` that lifts to an essentially
square-integrable representation `π = L(Δ)` of `GL_r(F)`. It combines four results:

- Zou, *Local metaplectic correspondence and applications*, Proposition 3.10 (2): `r_{β,γ}(π̃)`
  is nonzero exactly when `r_{β,γ}(π)` lies in `Sqrt^(n)(G_γ)`, and then `r_{β,γ}(π̃)` is
  irreducible, essentially square-integrable and lifts to `r_{β,γ}(π)`;
- Zou's Proposition 3.4: a metaplectic tensor product of representations `σ̃ᵢ` lifting to `πᵢ`
  lifts to `π₁ ⊗ π₂`;
- Zou's Remark 3.3 for the Levi subgroup `GL_l × GL_{r-l}`: such a lift in `Sqrt^(n)(G_γ)` is
  unique;
- Zelevinsky's Proposition 9.5: the Jacquet module of `L(Δ)` along `(l, r - l)` is zero unless
  the rank `R` of the base divides `l`, and for `l = qR` it is
  `L([ν^(m-q) ρ, ν^(m-1) ρ]) ⊗ L([ρ, ν^(m-q-1) ρ])`.

"Lifts to" is `IsKPCharacterLift`, Zou's character relation (3.2), defined in the module
`Langlands.Covering.KazhdanPatterson.KPCharacterLift`.

This file states the result and does not prove it.

## The data

- `F : Type` is a nonarchimedean local field of characteristic zero, `hζ` provides a primitive
  `n`-th root of unity in `F`, `hn : (n : F) ≠ 0`, and `H` is the Hilbert norm-residue pairing
  of `F` or its inverse.
- `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
  `G s = (K s).pointwiseMul (determinantTwist H c)` form the family, indexed by the rank `s`, of
  Kazhdan–Patterson covers of `GL_s(F)` with twist `c`; `D s` is local splitting data for
  `G s`, and `ε` is a faithful character of `μ_n(F)`. These binders are those of
  `KPSegmentHeadCorrespondenceStatement`.
- `T = LocalFieldData.ofInstances F`; segments of `GL` are `Segment T` of the module
  `Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts`.
- `Δ` is a segment with base `ρ` of rank `R = Δ.rank` and length `m = Δ.length`. `A` is a
  supercuspidal representation of `GL_R(F)` representing `ρ`, with central character `ωρ`.
- `π` is a representation of `GL_{deg Δ}(F)` with `IsSegmentHead T Δ π`, that is, `L(Δ)`, the
  unique irreducible quotient of `A × Aν × ⋯ × Aν^(m-1)`. Its central character `ω` is trivial
  on `μ_n(F)`.
- `r = deg Δ`, through the equation `hΔ : r = Δ.degree`; `π` is transported to `GL_r(F)` by
  `GeneralLinear.reindex (finCongr hΔ)`.
- `L` is a genuine representation of the cover `G r` (an object of
  `KPGenuineSmoothRep (G r) (D r).topology ε`) that is irreducible, essentially
  square-integrable modulo the centre for every Haar measure on the quotient of the cover by its
  centre, and lifts to `π`.

## The assertion

**Part 1.** For `0 < l < r`, the normalized Jacquet module
`kpNormalizedJacquet (G r) (D r) hn ε (BlockShape.ofPair l (r - l) …)` of `L` is nontrivial if
and only if `R ∣ l` and `ωρ(ζ)^(l / R) = 1` for every `ζ` in `μ_n(F)`.

By Zelevinsky's Proposition 9.5, `r_{(l, r-l)}(π)` is zero unless `R ∣ l`. For `l = qR` it is
`L(Δ_top) ⊗ L(Δ_bottom)` with `Δ_top = [ν^(m-q) ρ, ν^(m-1) ρ]` of length `q` and
`Δ_bottom = [ρ, ν^(m-q-1) ρ]` of length `m - q`. The character `ν = |det|` is trivial on roots
of unity, so the central characters of the two factors agree on `μ_n(F)` with `ωρ^q` and
`ωρ^(m-q)`. Since `ω` restricts to `ωρ^m` on `μ_n(F)` and is trivial there, both are trivial
exactly when `ωρ^q` is. Zou's Proposition 3.10 (2) then gives Part 1.

**Part 2.** Let `r₁ + r₂ = r` with `r₁, r₂ > 0`, and let `σ̃₁` and `σ̃₂` be genuine irreducible
representations of the covers `G r₁` and `G r₂` that lift to segment heads `π₁ = L(Δ₁)` and
`π₂ = L(Δ₂)`, with `r₁ = deg Δ₁` and `r₂ = deg Δ₂`, whose central characters are trivial on
`μ_n(F)`. Suppose the normalized Jacquet module of `L` along `(r₁, r₂)` is a metaplectic tensor
product of `σ̃₁` and `σ̃₂` (`IsGenuineMetaplecticTensorProduct`, for some character `ωt` of the
centre of `G r` and some map data `m` from the block Levi cocycle to `G r`). Then
`Δ₂.base = Δ.base`, `Δ₁.base` is `Δ.base` twisted by `ν^(Δ₂.length)` (`CuspidalDatum.twist`),
and `Δ₁.length + Δ₂.length = Δ.length`. So `Δ₁ = Δ_top` and `Δ₂ = Δ_bottom`.

By Proposition 3.10 (2) the Jacquet module lifts to `r_{(r₁, r₂)}(π) = L(Δ_top) ⊗ L(Δ_bottom)`,
which lies in `Sqrt^(n)`. By Proposition 3.4 it also lifts to `π₁ ⊗ π₂`, which lies in
`Sqrt^(n)` by hypothesis. Remark 3.3 for the Levi gives `π₁ ≃ L(Δ_top)` and
`π₂ ≃ L(Δ_bottom)`. The cuspidal support of `L(Δ')` is the set of members of `Δ'`, which
determines `Δ'`.

The assertion is stated in this direction, from a given realization as a metaplectic tensor
product to the segments, because the factors of a realization are determined only up to twists
that cancel in the tensor product.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`.
  "Page 10 of 33": `Sqrt^(n)_ω(G_β)`, Remark 3.3 and Proposition 3.4. "Page 13 of 33":
  Proposition 3.10, with its proof on pages 13–16.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210. Source
  `zelevinsky-1980-induced-ii`. §9.1, printed p. 197: `⟨Δ⟩^t`, the unique irreducible quotient
  of `ρ × νρ × ⋯ × ρ'`. §9.5, printed p. 198: its Jacquet modules along maximal parabolic
  subgroups.
