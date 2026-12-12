# Uniqueness of essentially square-integrable lifts

`KPLinearLiftUniquenessStatement` states Remark 3.3 of Zou, *Local metaplectic correspondence
and applications*, for the full group `G_r = GL_r(F)`, that is, for the composition `β = (r)`.
A genuine irreducible representation `π̃` of the Kazhdan–Patterson cover of `GL_r(F)` has at
most one lift, up to equivalence, among the irreducible essentially square-integrable
representations of `GL_r(F)` whose central character is trivial on `μ_n(F)`.

"`π̃` lifts to `π`" is `IsKPCharacterLift`, Zou's character relation (3.2), defined in the
module `Langlands.Covering.KazhdanPatterson.KPCharacterLift`.

This file states the remark and does not prove it.

## The data

The binders are those of `KPMetaplecticCorrespondenceStatement`:

- `F : Type` is a nonarchimedean local field of characteristic zero; `hζ` provides a primitive
  `n`-th root of unity in `F`, `hn : (n : F) ≠ 0`, and `H` is the Hilbert norm-residue pairing
  `KTheory.hilbertNormResiduePairing hζ` or its inverse.
- `r` is positive. `K = steinbergKPCocycle hc ψ n hn hA H 0` for a coefficient map `ψ` on the
  kernel of the Steinberg projection that takes the value `H⁻¹ x y` on every Steinberg defect,
  and `G = K.pointwiseMul (determinantTwist H c)` is the factor set of the Kazhdan–Patterson
  cover with twist `c`. `D` is local splitting data for the projection of `G` and supplies the
  topology of the cover; `ε` is a faithful character of `μ_n(F)`.
- `πt` is a representation of the cover on a complex vector space `V : Type`.
- `π₁` and `π₂` are representations of `GL_r(F)` on `W₁ W₂ : Type`, essentially
  square-integrable (`JacquetLanglands.IsEssentiallySquareIntegrable`), with central characters
  `ω₁` and `ω₂` (`HasScalarCharacter … GeneralLinear.scalar`) that are trivial on `μ_n(F)`.

`IsKPCharacterLift` already contains the irreducibility of `πt` and of the representation of
`GL_r(F)`, the genuine action of `μ_n(F)` on `πt` through `ε`, and the admissibility needed for
character values. The statement therefore needs no separate irreducibility hypotheses.

## The assertion

If `IsKPCharacterLift hn K H c D ε πt π₁` and `IsKPCharacterLift hn K H c D ε πt π₂`, then
`π₁` and `π₂` are equivalent (`Nonempty (π₁.Equiv π₂)`).

The central characters `ω₁` and `ω₂` are not assumed equal. Zou's remark is phrased for
`π` in `Sqrt^(n)_ω(G_r)`, the representations in `Sqrt_ω(G_r)` whose central character is
trivial on `μ_n(F)`; its argument determines the character of `π` on a dense subset of the
elliptic locus, with no reference to `ω`.

## Zou's argument

Let `x` be an element of `GL_r(F)` such that `xⁿ` is elliptic. Zou observes that the `t` in
(3.2) are then the `ζ x` with `ζ` in `μ_n(F)`, and that for `π` in `Sqrt^(n)_ω(G_r)` the right
side of (3.2) becomes `n (d_F(d_r) |n|_F^{r/2})⁻¹ Δ(x) θ_π(x)`. Such `x` form a dense subset of
the elliptic locus, so `π` is determined by `π̃` through (3.2).

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`.
  "Page 10 of 33": the set `Sqrt^(n)_ω(G_β)` and Remark 3.3. §3.1, "Page 9 of 33": the
  relation (3.2).
