# Flicker's local metaplectic correspondence for the cover of `GL_2`

`KPRankTwoLocalCorrespondenceStatement` states the local Theorem of §5.2 of Flicker,
*Automorphic forms on covering groups of GL(2)*, together with two assertions of its
Corollary, for the `n`-fold cover of `GL_2(F)` over a nonarchimedean local field `F` of
characteristic zero. Flicker's local theorem describes which representations of `GL_2(F)` are
obtained from genuine representations of the cover. In Flicker's definition (§5.0, Definition 1),
two representations correspond when their characters satisfy a character identity and their
central characters are related by `ω(z) = ω̃(zⁿ)`. The statement keeps this shape. The
character identity it uses is the relation (3.2) of Zou, *Local metaplectic correspondence and
applications*, for the group `GL_2(F)`; see "The character relation" below.

This file states the theorem and does not prove it.

## The data

- `F` is a nonarchimedean local field of characteristic zero (`CharZero F`). Flicker works with
  the completions `F_v` of a number field that contains a primitive `n`-th root of unity (§0.1).
  Every finite extension of `ℚ_p` that contains the `n`-th roots of unity is such a completion,
  so characteristic zero is the setting of Flicker's local results.
- `n` is positive, `F` contains a primitive `n`-th root of unity (`hζ`), so `μ_n(F)` has `n`
  elements, and `n` is nonzero in `F` (`hn`). Flicker fixes `n ≥ 2` (§0.1). For `n = 1` the
  cover is split and the statement says that a representation corresponds to itself, so the
  statement does not exclude it.
- The cover is the Kazhdan–Patterson cover of `GL_2(F)` with twist `0`, built as in
  `KPMetaplecticCorrespondenceStatement` with `r = 2` and `c = 0`. `H` is the Hilbert symbol
  `KTheory.hilbertNormResiduePairing hζ` or its inverse, and
  `K = steinbergKPCocycle hc ψ n hn hA H 0` for a coefficient map `ψ` on the kernel of the
  Steinberg projection that takes the value `H⁻¹ x y` on every Steinberg defect.
  `G = K.pointwiseMul (determinantTwist H 0)` is the factor set of the cover. `D` is local
  splitting data for the projection of `G` and supplies the topology of the cover. `ε` is a
  faithful character of `μ_n(F)`.

### Flicker's cover is the cover with twist `0`

Flicker uses Kubota's cocycle, given by the norm residue symbol of degree `n` (§0.2). Kazhdan and
Patterson note that for `r = 2` their cocycle is a simpler version of Kubota's (*Metaplectic
forms*, §0.1, printed p. 41). Flicker and Kazhdan, comparing their results with Flicker's paper,
say that their twisting parameter is `m = 0` in Flicker's paper (*Metaplectic correspondence*,
printed p. 109). The statement therefore uses the twist `c = 0`. The Hilbert symbol is used in
either direction, since the two conventions for the norm residue symbol are inverse to each
other.

## The relation "`π̃` corresponds to `π`"

Inside the statement, `Corresponds L W π` says, for a genuine representation `L` of the cover
and a representation `π` of `GL_2(F)` on a complex vector space `W`, that:

1. `IsKPCharacterLift hn K H 0 D ε L.obj.representation π` holds; and
2. there are characters `ω : Fˣ →* ℂˣ` and `ω̃` of the centre of the cover such that `ω̃` is
   the central character of `L` (`HasScalarCharacter` along the inclusion of the centre), `ω`
   is the central character of `π` (`HasScalarCharacter π GeneralLinear.scalar ω`), and
   `ω̃(s(zⁿ)) = ω(z)` for every `z` in `Fˣ`.

Here `s(zⁿ)` is `scalarPowerLift G n z`, the section of the factor set `G` at the scalar matrix
`zⁿ · 1_2`; `scalarPowerLift_mem_center` places it in the centre. The second clause is
Flicker's condition `μ'(z) = μ(zⁿ)` on the central characters (Definition 1), in the form (3.1)
of Zou. The section "The element `s(zⁿ)`" of `KPMetaplecticCorrespondenceStatement.md`
explains why `s(zⁿ)` does not depend on the choice of the section once the factor set on the
diagonal torus is fixed.

### The character relation

`IsKPCharacterLift` is defined in the module
`Langlands.Covering.KazhdanPatterson.KPCharacterLift`. It contains the irreducibility of both
representations, the genuine action of `μ_n(F)` on `π̃`, the admissibility of both, and Zou's
identity (3.2) at every `x` with `xⁿ` regular semisimple:
`Δ(xⁿ) θ_π̃(x*) = (d_F(d_2) |n|_F)⁻¹ ∑_{tⁿ = xⁿ} Δ(t) θ_π(t) ε(x*/t*)`, where `x*` is the star
map `kpTwistedStarMap`. For `r = 2` and `c = 0`, `d_2 = gcd(n, 1) = 1`, so the constant is
`|n|_F⁻¹`.

Flicker's Definition 1 is a character identity of the same kind, required whenever `gⁿ` is
regular: the character of `π̃` at the element `g̃` attached to `g` by Flicker's map `g ↦ g̃`
(§0.3), multiplied by a discriminant factor (§1.2), is expressed through the values of the
character of `π`, multiplied by the same factor, at the elements `h` with `h̃ = g̃`. Flicker
remarks that the right side is the average of these values over the conjugacy classes of such
`h`, and that the identity is equivalent to `tr π̃(f̃) = tr π(f)` for all pairs of functions
with matching orbital integrals.

The statement uses Zou's form (3.2) of this identity, which `IsKPCharacterLift` implements for
every `r`. Zou's Remark 3.1 compares (3.2) with the relation of Flicker and Kazhdan, *Metaplectic
correspondence*, §26, which extends Flicker's correspondence to `GL_r`. Flicker and Kazhdan
state that for `r = 2` their local theorem gives a complete description of the local
correspondence, and they list corrections to Flicker's paper: a missing sum in (5) on p. 159
and a regularity argument on p. 160 (printed p. 109). The normalizing constant of (3.2) differs
in form from Flicker's averaging; a proof of the statement has to match the two normalizations
or derive the assertions for (3.2) directly.

## The assertion

Write `Rep` for `KPGenuineSmoothRep G D.topology ε` with carriers in `Type`: smooth
representations of the cover on which `inl a` acts by `ε(a)`. The statement is the conjunction
of four assertions.

1. **Existence** (Theorem, first sentence). Every `L` in `Rep` that is irreducible
   (`SmoothRep.IsIrreducible`) and admissible (`IsAdmissible`: smooth, with finite-dimensional
   spaces of vectors fixed by each open subgroup) corresponds to some representation `π` of
   `GL_2(F)` on a complex vector space in `Type`.
2. **Injectivity** (Corollary, "the correspondence is one-to-one"). If `L` corresponds to `π`,
   `L'` corresponds to `π'`, and `π` and `π'` are equivalent (`Representation.Equiv`), then `L`
   and `L'` are isomorphic in `Rep`.
3. **Supercuspidal representations of `GL_2(F)`** (Theorem, second sentence). Every irreducible
   supercuspidal representation `π` of `GL_2(F)` (`GeneralLinear.IsSupercuspidal`: admissible,
   with zero Jacquet modules for every proper block parabolic and its conjugates) whose
   central character `ω` is trivial on `μ_n(F)` corresponds to some `L` all of whose
   Jacquet modules along proper standard parabolic subgroups of the cover vanish
   (`IsKPQuasicuspidal G D hn`).
4. **Odd `n`** (Corollary, "if `n` is odd then supercuspidal representations correspond to
   supercuspidal representations"). If `n` is odd, `L` is quasicuspidal and `L` corresponds to
   `π`, then `π` is supercuspidal.

Flicker calls a character of `F^×` *even* when it is trivial on `μ_n(F)`; this is the condition
on `ω` in assertion 3. The relation (3.1) forces it for every `π` that corresponds to some `L`,
since `s(ζⁿ) = s(1)` is the identity for `ζ` in `μ_n(F)`.

In assertions 3 and 4, a genuine representation `L` that corresponds to some `π` is irreducible
and admissible, because `IsKPCharacterLift` contains both conditions. Such an `L` is then
supercuspidal in the sense of Jacquet modules exactly when `IsKPQuasicuspidal` holds:
`IsKPQuasicuspidal` asks for the vanishing of the Jacquet modules for the standard proper
parabolic subgroups only, and the Jacquet module for a conjugate parabolic subgroup is the
conjugate of the Jacquet module for the standard one.

In assertion 2, the hypothesis that both `L` and `L'` correspond to representations includes
the relation of their central characters to those of `π` and `π'`, as in Flicker's Definition 1.

## What the statement does not include

- The rest of the description of the image in Flicker's Theorem: even special representations
  `σ(η')` come from the square-integrable subquotient `σ̃(η̃)` of the principal series, even
  one-dimensional representations from the corresponding quotient, and, for even `n`, odd
  special representations from supercuspidal representations of the cover. The principal
  series case (§2.1) is part of assertion 1 only as existence.
- From the Corollary: class 1 representations correspond to class 1 representations;
  square-integrable representations correspond to square-integrable representations (the
  module `KPMetaplecticCorrespondenceStatement` states this for every `r`, as a bijection
  between essentially square-integrable representations with related central characters);
  the identification with the Weil representations for `n = 2`; and the completeness of
  square-integrable representations on the cover.
- The archimedean places (§2.4).
- The global theorem of §5.3.

## Sources and provenance

- Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent. Math. 57 (1980),
  no. 2, 119–182, doi:10.1007/BF01390092. Source `flicker-1980-covering-groups-gl2`; the PDF
  page is the printed page minus 118.
  - §0.1, printed p. 123: `n ≥ 2`, the number field `F` containing a primitive `n`-th root of
    unity, its completions `F_v`.
  - §0.2, printed pp. 124–125: covering groups and Kubota's cocycle, given by the norm residue
    symbol of degree `n`.
  - §5.0, printed pp. 171–172: Definition 1 of the local correspondence by the character
    identity and the relation `μ'(z) = μ(zⁿ)` of central characters.
  - §5.2, printed pp. 174–175: even characters, the Theorem, and its Corollary.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. Printed p. 109: for `r = 2`
  the local theorem gives a complete description of the local correspondence; `m = 0` in
  Flicker's paper; corrections to Flicker's pp. 159 and 160.
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984).
  Source `kazhdan-patterson-1984-metaplectic-forms`. §0.1, printed p. 41: for `r = 2` the
  cocycle is a simpler version of Kubota's.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`. §3.1,
  "Page 9 of 33": the relations (3.1) of central characters and (3.2) of characters.
