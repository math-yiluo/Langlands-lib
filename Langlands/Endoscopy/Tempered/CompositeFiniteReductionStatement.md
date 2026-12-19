# Global inputs for the nonarchimedean composite identity

The module `Langlands.Endoscopy.Tempered.CompositeFiniteReductionStatement` states
`CompositeFiniteReductionStatement`. This is the reduction in the proof of
[Arthur, Lemma 6.6.3, p. 358] and [Mok, Proposition 7.7.1, p. 214]. The
composite character identity

  `Θ̃_φ(f) = S^{G₊}_{φ₊} ⊗ S^{G₋}_{φ₋}(f^G)`

at a nonarchimedean place `u` follows from the global comparison of linear forms
for a globalization `φ̇` [Arthur, Lemma 5.4.2, p. 286; Mok, Lemma 6.4.2] and
from the identities at the other places. The conclusion is
`CompositeData.ProductIdentity` for `L.toCompositeData`, the genuine composite
datum of `CompositeFiniteData`. The module states the reduction and does not
prove it. Each input is a Prop-valued hypothesis of the statement.

## The places

The global data reuse `Langlands.Endoscopy.Real.RestrictedTrace`, the
formulation of the global comparison in the Library. `P : Setting` is a
globalization over a totally real field `P.K`, which has degree greater than one
under `Membership`. It has standard degree `P.N`, with the composite global parameter split into `P.left`
and `P.right`. `D : ComparisonData P` holds the twisted and stable global forms.
`T : PureTests D (family L d aux fin)` realizes global tests as tensors over the
places. The local form pairs are given by `family L d aux fin`.

* The real places are indexed by `Option A`. `d` is the pair at the real place
  that `RestrictedTrace` calls distinguished, and `aux a` is the pair at each
  other real place. In this statement the distinguished real place is one of
  the real places, where `Separation` supplies an isolating test. It is not the
  place of the conclusion.
* The retained finite places are indexed by `Option S` through
  `T.places.retained`. `none` is the place `u`, carrying `L.forms`, the pinned
  forms of the local data. Each `s : S` is another retained finite place with
  pair `fin s`. At the omitted finite places the pure tests are spherical units
  (`Normalized`).

`Globalizes L P u` relates the globalization to the local data at
`u = T.places.retained none`. The completion of `P.K` at `u` is isomorphic to
`F`. The series is Arthur's exactly when `σ = 1`. The global degree is
`n₊ + n₋`, and the two global factors have degrees `n₊` and `n₋`.
[Arthur, Proposition 6.3.1, p. 321] produces such a globalization with
controlled components at the other places. Mok's analogue gives one whose
components outside the archimedean places and `u` are spherical [Mok,
Proposition 7.3.1, p. 198]. In that case `S` can be empty.

## Local inputs at the other places

`RetainedInput N P` is the identity at a retained finite place `v ≠ u`
[Arthur, p. 358]. It has two cases.

* `descent`. The centralizer of `φ̇_v` is infinite. Then the two forms of `P`
  are pulled back from a pair `Q` along one linear map `T` of tests. These are
  the descent formulas. `Q` satisfies its identity, which is the induction
  hypothesis in degree `m < N`. In Lean `m` is a natural number with `m < N`.
  A `LocalFormPair` carries no degree, so the link between `Q` and `m` is part
  of the intended application. `Real.FiniteLocalComparison` gives a finer
  formulation of this descent (`Descends`, `LowerIdentities`).
* `small`. The centralizer is finite. By condition (ii) of Arthur's
  Proposition 6.3.1 this leaves `N < 4`, with `φ̇_v` a sum of `N`
  inequivalent characters of order at most two. Arthur obtains the identity
  from [Arthur, Lemma 6.4.1, p. 332]. That lemma is the local intertwining
  relation for nonarchimedean `F` when `r ≤ 3` and all `N_i = 1`. The case asks
  for the identity itself, with `N < 4`.

`NonzeroTests d aux fin` asks for a test with nonzero stable value at every
place other than `u`: the distinguished real place, each auxiliary real place
and each `s : S`. `(family L d aux fin).RealFormsAgree` asks that the twisted
and stable forms agree at every real place. Arthur takes these from the theory
of twisted endoscopy for real groups [Mezo]. Mok likewise refers to the
archimedean theory of twisted endoscopy.

## The statement

`CompositeFiniteReductionStatement` takes local data `L`, a globalization `P`
with comparison data `D`, finite index types `A`, `S`, local pairs `d`, `aux`,
`fin` and pure tests `T`. If all inputs below hold, then
`L.toCompositeData.ProductIdentity`.

## Input audit

`N = n₊ + n₋` is the standard degree of the composite datum, and
`n₊, n₋ < N` by `Composite.degree_pos`. Each input is listed with its standard
degree and with whether it is a smaller-degree result or a same-degree result.

| Input | Content and source | Degree | Kind |
|---|---|---|---|
| `Globalizes L P u` | globalization of `(G, φ)` with completion `F` at `u` [Arthur, Prop. 6.3.1; Mok, Prop. 7.3.1] | `N` | same degree, a construction of global data that asserts no local identity |
| `P.Membership` | the family of global parameters and the chosen composite `φ̇`, including the strict bounds `n₊, n₋ < N` on its factors [Arthur, (6.6.2); Mok, (7.7.1)] | `N` | same degree, conditions on the globalization |
| `P.ArchTests` | the archimedean isolation hypotheses [Arthur, Assumption 5.4.1, p. 285; Mok, Assumption 6.4.1, p. 178] | `N` | same degree, conditions on the globalization |
| `D.StableModel` | the stable product character `B(l ⊠ r) = B₁(l) B₂(r)` built from the two factors, with continuity of the stable discrete form on the product | factors `n₊`, `n₋` | smaller degree, stable characters of the factors |
| `D.Expansion` | the stabilized twisted trace formula and the spectral expansion of the discrete part at `φ̇`, with the coefficient `c = ι_G w₁ w₂ ≠ 0` [Arthur, pp. 287–289; Mok, pp. 179–182] | `N` | same degree, the stabilized twisted trace formula |
| `D.SmallerDegree` | the stable multiplicity formulas for the two factors and the vanishing of the other product contributions | `n₊`, `n₋` and factor degrees of competing products, all `< N` | smaller degree |
| `T.Normalized` | spherical units of value one at the omitted places, the measure ratios and the global Whittaker-normalized operator as a tensor product of local ones | `N` | same degree, the fundamental lemma and normalizations |
| `T.Factorization` | transfer of pure tensors and the factorization of both global forms over the places | `N` | same degree, existence of transfer and factorization |
| `T.Separation` | an isolating real test with nonzero real twisted product [Arthur, p. 287; Mok, pp. 179–180] | `N`, archimedean | same degree, a separation result at the real places |
| `RealFormsAgree` | the composite identity at every real place [Mezo] | `N`, archimedean | same degree, a nonprincipal transfer identity at the real places |
| `RetainedInput.descent` | descent formulas at `v` | `N` | same degree, compatibility of transfer and characters with parabolic descent |
| `RetainedInput.descent`, `lower` | the identity for the descended pair | `m < N` | smaller degree |
| `RetainedInput.small` | the identity at `v` for `N < 4` [Arthur, Lemma 6.4.1] | `N < 4` | same degree, a case of the local intertwining relation |
| `NonzeroTests` | a test with nonzero stable value at each other place | transfer in degree `N`, packet distributions in `n₊`, `n₋` | stable packet distributions of smaller degree, through transfer |

The local data `L` are not hypotheses of the reduction, but they carry two
pieces of content. `packetValue` holds the stable packet distributions of
`φ₊`, `φ₋` in degrees `n₊`, `n₋`, which is smaller degree. `irreducible` and
`attached` identify `π` with the induced representation, by the local
classification for general linear groups.

Three same-degree inputs are local identities rather than global or
normalizing statements. The proof of the statement uses all of them as stated.

* `RealFormsAgree` is the archimedean composite identity in degree `N`. Arthur
  and Mok take it from [Mezo]. The Library's archimedean composite comparison
  (`Langlands.Endoscopy.Real.RestrictedTrace`, after AGIKMS Appendix E.3)
  requires its inputs to be established without [Arthur, Lemma 6.6.3] and
  [Mok, Proposition 7.7.1].
* `RetainedInput.small` is a case of the same-degree local intertwining
  relation. Arthur proves Lemma 6.4.1 directly for these parameters, by
  computation in §6.4, before Lemma 6.6.3. The statement does not derive it from
  a general local intertwining relation.
* The descent formulas in `RetainedInput.descent` are compatibilities in degree
  `N`. The identity they transport is of smaller degree.

The global comparison of linear forms, the composite part of [Arthur,
Assumption 5.1.1, Lemma 5.4.2] and [Mok, Hypothesis 6.1.1(a), Lemma 6.4.2], is
not an input. The Library's `restrictedComparison` derives it from
`Membership`, `ArchTests`, `StableModel`, `Expansion` and `SmallerDegree`.

## References

* [Arthur] J. Arthur, *The endoscopic classification of representations:
  orthogonal and symplectic groups*, AMS Colloquium Publications 61, 2013,
  Assumption 5.1.1, Assumption 5.4.1 p. 285, Lemma 5.4.2 p. 286,
  pp. 287–289, Proposition 6.3.1 p. 321, Lemma 6.4.1 p. 332, Lemma 6.6.3
  pp. 357–358.
* [Mok] C. P. Mok, *Endoscopic classification of representations of
  quasi-split unitary groups*, arXiv:1206.0882v5 (2013), published in
  Mem. Amer. Math. Soc. 235 (2015), no. 1108; page numbers are those of
  arXiv version 5: Hypothesis 6.1.1, Assumption 6.4.1 p. 178, Lemma 6.4.2, pp. 179–182,
  Proposition 7.3.1 p. 198, Proposition 7.7.1 p. 214.
* [Mezo] P. Mezo, *Character identities in the twisted endoscopy of real
  reductive groups*, Mem. Amer. Math. Soc. 222 (2013), no. 1042.
* [AGIKMS] H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and
  S. W. Shin, *Local intertwining relations and co-tempered A-packets of
  classical groups*, arXiv:2410.13504v3, Appendix E.3.
