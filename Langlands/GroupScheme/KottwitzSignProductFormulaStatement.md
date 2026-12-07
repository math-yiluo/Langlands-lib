# Kottwitz's sign of a reductive group and its product formula

`Langlands.GroupScheme.KottwitzSignProductFormulaStatement` is a proposition definition (a
`def` returning `Prop`). This module states it and does not prove it.

Informally: let `F` be a number field and `G` a connected reductive group over `F`. For every
place `v` of `F` let `e(G_v) = ±1` be Kottwitz's sign of the group `G_v` obtained by extension
of scalars to the completion `F_v`. Then `e(G_v) = 1` for all but finitely many `v`, and
`∏_v e(G_v) = 1`.

Kottwitz (1983) constructs `e(G)` for a connected reductive group `G` over any field as an
element of the Brauer group whose square is trivial; over a local field it is a sign. He then
proves explicit formulas for it. The Library has no Brauer groups of local fields and no
non-abelian second cohomology, so this module defines the sign by those explicit formulas and
states the product formula for them.

## Definitions

Throughout, `GroupScheme (Spec (CommRingCat.of k))` is the Library's type of group schemes over
a field `k`, and `QuasiSplitInnerForm G` (module `Langlands.GroupScheme.Rational.QuasiSplitInnerForm`)
is a presentation of `G` as an inner twist of a quasi-split group `q.model`: a local isomorphism
`q.model ≅ G` over a finite Galois extension whose discrepancy is a cocycle with values in the
adjoint group of `q.model`.

- `baseChangeField G K`: the base change `G_K` of a group scheme `G` over `k` to a field `K`
  with a `k`-algebra structure. It abbreviates the Library's `GroupScheme.baseChange` along
  `Spec K → Spec k`.
- `kottwitzRankSign q`: for a group `G` over a field `k` and a presentation `q` of `G` as an
  inner twist of `G* = q.model`, the sign `(-1)^(r(G*) - r(G))` in `ℤˣ`, where `r` is the
  Library's `splitRank` (the largest number of factors of a closed split torus `𝔾_m^n ⊆ G`),
  read in `ℕ` through `ENat.toNat`.
- `positiveInertiaIndex φ B`: for a bilinear form `B` on a vector space `V` over a field `K`
  and a ring homomorphism `φ : K →+* ℝ`, the largest dimension of a subspace `W ⊆ V` on which
  `w ↦ φ (B w w)` is positive definite (the supremum in `ℕ` of these dimensions). For `φ` an
  isomorphism and `B` symmetric on a finite-dimensional space, this is the number of positive
  squares in Sylvester's law of inertia.
- `killingPositiveIndex G K φ`: for an affine group scheme `G` over `k` and a `k`-field `K`, the
  positive index of inertia of the Killing form `(X, Y) ↦ tr(ad X ∘ ad Y)` (Mathlib's
  `LieModule.traceForm` of the adjoint module) of the Lie algebra `Lie(G) ⊗_k K`, read through
  `φ`. The Lie algebra is the Library's dual-number tangent module `Additive (lieKernel G K)`
  with the bracket of `Langlands.GroupScheme.Lie.FieldAlgebraLie`.
- `kottwitzRealSign G K φ q`: for a group `G` over `F`, a field `K` over `F` with an
  isomorphism `φ : K ≃+* ℝ`, and a presentation `q` of `G_K` as an inner twist of
  `G* = q.model`, the sign `(-1)^((p(G*) - p(G)) / 2)` in `ℤˣ`, where `p(G*)` and `p(G)` are
  `killingPositiveIndex q.model K φ` and `killingPositiveIndex G K φ`. The division is integer
  division in `ℤ`; it is exact for connected reductive `G` (see below).

## The statement

`KottwitzSignProductFormulaStatement` says: for every number field `F` and every group scheme
`G` over `F` with `IsConnectedReductive G`, and for every choice of

- a presentation `qf v` of `G_{F_v}` as an inner twist of a quasi-split group, at every finite
  place `v` (an element of `HeightOneSpectrum (𝓞 F)`, with `F_v = v.adicCompletion F`),
- a presentation `qr w` of `G_{F_w}` as an inner twist of a quasi-split group, at every real
  place `w` (an `InfinitePlace F` with `w.IsReal`, with `F_w = w.Completion` identified with
  `ℝ` by `InfinitePlace.Completion.ringEquivRealOfIsReal`), whose models are affine,

the set of finite places `v` with `kottwitzRankSign (qf v) ≠ 1` is finite, and

`(∏ᶠ v, kottwitzRankSign (qf v)) * ∏_w kottwitzRealSign G F_w φ_w (qr w) = 1`,

the second product running over the real places. Complex places are omitted because Kottwitz's
sign is `1` there. The finiteness clause makes the first product meaningful: `∏ᶠ` over an
infinite support is `1` by convention.

## Why these formulas are Kottwitz's sign

Kottwitz (1983) writes `G'` for a quasi-split inner form of `G`.

**Nonarchimedean places.** On printed p. 289 Kottwitz defines `r(G)` as the `F`-rank of the
derived group of `G`, and on printed pp. 296–297 he proves `e(G) = (-1)^(r(G') - r(G))` over a
nonarchimedean local field `F`.

*Derived.* The difference `r(G') - r(G)` equals `rank_F G' - rank_F G`, the difference of the
split ranks of the groups themselves. Indeed `rank_F G = rank_F G^der + rank_F Z(G)°`, since
the multiplication `Z(G)° × G^der → G` is a central isogeny and split ranks are additive on
products and invariant under isogeny. An inner twisting `G' → G` restricts to an
`F`-isomorphism of the centres, because inner automorphisms act trivially on the centre, so
`Z(G)°` and `Z(G')°` have the same split rank. The split rank of a group of finite type is at
most its dimension, so reading it through `ENat.toNat` loses nothing. Thus `kottwitzRankSign q`
is `e(G)` at every finite place.

**Real places.** On printed p. 289 Kottwitz defines `q(G)` as half the dimension of the
symmetric space attached to the simply connected cover of the derived group of `G`, and notes
that `q(G') - q(G)` is always an integer although `q(G)` may be a half-integer. On printed
pp. 295–296 he proves `e(G) = (-1)^(q(G') - q(G))` over `ℝ`.

*Derived.* For a connected reductive group `G` over `ℝ`, the positive index of inertia
`p(G)` of the Killing form of `𝔤 = Lie(G)(ℝ)` is `2 q(G)`. Write `𝔤 = 𝔷 ⊕ 𝔤^der` with `𝔷`
the centre. Since `ad Z = 0` for `Z ∈ 𝔷`, the Killing form vanishes on `𝔷` and pairs `𝔷` with
`𝔤` trivially. For `X, Y ∈ 𝔤^der`, `ad X ∘ ad Y` kills `𝔷` and preserves `𝔤^der`, so the
Killing form of `𝔤` restricts to the Killing form of `𝔤^der`. Take a Cartan decomposition
`𝔤^der = 𝔨 ⊕ 𝔭`. The Killing form is negative definite on `𝔨`, positive definite on `𝔭`,
and `𝔨 ⊥ 𝔭`, so `p(G) = dim 𝔭`. In characteristic `0` the simply connected cover of `G^der`
has the Lie algebra `𝔤^der`, and the symmetric space of its real points has dimension `dim 𝔭`.
Hence `q(G') - q(G) = (p(G') - p(G)) / 2`. The integrality of `q(G') - q(G)` is what makes
the integer division in `kottwitzRealSign` exact. The Killing form of `Lie(G) ⊗_F F_w`, read
through `φ_w : F_w ≃ ℝ`, is the Killing form of `Lie(G_{F_w})(ℝ)`. So `kottwitzRealSign` is
`e(G_{F_w})` at every real place.

**Complex places.** On printed p. 295 Kottwitz notes that `e(G) = 1` over `ℂ`, the Brauer group
of `ℂ` being trivial.

**Choices.** A quasi-split inner form of `G` is unique up to isomorphism, and split ranks and
Killing indices are invariant under isomorphism. So both signs depend only on the group, not on
the presentation `q`, and the statement for all choices of `qf` and `qr` is the statement for
any one choice. Every completion of a connected reductive group is an inner twist of a
quasi-split group, so presentations exist. A form of an affine group scheme is affine, so the
affineness hypothesis on the models `(qr w).model` holds for connected reductive `G`. It is
assumed in the statement because `killingPositiveIndex` needs an affine group.

**Product formula.** Kottwitz's Proposition on printed p. 297 states that for a global field
`F`, `e(G_v) = 1` for all but finitely many places `v` and `∏_v e(G_v) = 1`. His proof:
`G_v` is quasi-split for almost all `v`, and `e(G_v)` is computed from the local invariants of
one global Brauer class, whose sum is `0`. This module states the proposition for number
fields, with the explicit local formulas above in place of the cohomological `e(G_v)`.

## Sources

- R. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. Amer. Math. Soc.
  278 (1983), 289–297:
  - printed p. 289: `q(G)`, `r(G)`, and integrality of `q(G') - q(G)`;
  - printed p. 295: Corollary (1)–(7) and `e(G) = 1` over `ℂ`;
  - printed pp. 295–296: `e(G) = (-1)^(q(G') - q(G))` over `ℝ`;
  - printed pp. 296–297: `e(G) = (-1)^(r(G') - r(G))` over a nonarchimedean local field;
  - printed p. 297: Proposition (the product formula).
