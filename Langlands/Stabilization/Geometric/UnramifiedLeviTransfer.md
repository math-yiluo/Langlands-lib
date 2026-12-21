# Proposition 8.1 of the stable trace formula: the functions `s^G_M`

Module `Langlands.Stabilization.Geometric.UnramifiedLeviTransfer`. It states Proposition 8.1 of
J. Arthur, *A stable trace formula I. General expansions*, Doc. Math. 7 (2002), §8, pp. 104–107.
Fix finite sets `V ⊆ S` of places of the number field `F`. For each triple `(G, M, ζ)` with `G`
quasisplit, the proposition gives a function `s^G_M(ℓ)` on the set `L(M^V_S)`. It vanishes unless
`V` contains `V_ram(G)`, and it satisfies the identity

`(8.2)  r^G_M(ℓ) = Σ_{G' ∈ 𝓔_{M'}(G)} ι_{M'}(G, G') s^{G̃'}_{M̃'}(ℓ')`

for every triple `(G, M, ζ)` with `V_fund(G) ⊆ V`, every elliptic endoscopic datum `M'` of `M`,
and every `ℓ' ∈ L((M')^V_S)` with image `ℓ ∈ L^E(M^V_S)`. Here `r^G_M(ℓ)` is the function (8.1)
built from the weighted orbital integrals `r^G_M(k) = J_M(k, u^V_S)` of the unit and the
normalized transfer factors. Arthur includes `ζ` only to stress that the proposition is a case of
Local Theorem 1, and it plays no role, so the module does not record it.

This file states the proposition and does not prove it. It imports the module
`Langlands.Stabilization.Geometric.UnramifiedLeviSplitting`, which states the reduction of (8.2)
to one place (`UnramifiedLeviReductionStatement`).

## The data

`UnramifiedLeviSystem` abstracts the objects of the proposition on the places `S ∖ V`.

- `Pair` indexes the pairs `(G, M)` of a group and a Levi subgroup. `QuasiSplit p` says that `G` is
  quasisplit, and `Unramified p` says that `V` contains `V_ram(G)`.
- `endo p` and `stable p` are the sets `L^E(M^V_S)` and `L(M^V_S)`, with the embedding
  `stableIncl`. `transferred p` is the function (8.1) on `L^E(M^V_S)`, here an input. Arthur
  defines it only when `V` contains `V_ram(G)`. The recursion below uses its values only on such
  pairs.
- `Datum p` indexes the elliptic endoscopic data `M'` of `M`. `datumClasses p m` is the set
  `L((M')^V_S)`, and `image` is the map `ℓ' ↦ ℓ` to `L^E(M^V_S)`. `DatumRamified p m` says that
  `M'` ramifies at some place of `S ∖ V`, which happens exactly when `V` does not contain
  `V_ram(M')`, since `S` is large.
- `Ext p m` indexes the set `𝓔_{M'}(G)`. Arthur notes that `ι_{M'}(G, G')` vanishes unless `G'` is
  elliptic, so the sum in (8.2) is finite. The type `Ext p m` is therefore finite (`extFintype`),
  and it may be taken to be the finite set of elliptic elements. For each element, `target` is the
  quasisplit pair `(G̃', M̃')`, `transport` identifies `L((M')^V_S)` with `L(M̃'^V_S)`, and
  `coeff` is `ι_{M'}(G, G')`. Following Arthur, p. 106, if `M'` ramifies at a place of `S ∖ V`
  then each `s^{G̃'}_{M̃'}` vanishes by definition: `target_ramified` says that `V` then does not
  contain `V_ram(G̃')`.
- For quasisplit `G`, `trivial p h` is the datum `M' = M`. `trivialClasses` identifies `L(M^V_S)`
  with its elements, compatibly with the images (`image_trivial`). `self p h` is the element
  `G' = G` of `𝓔_M(G)`. Its coefficient is `1` (`coeff_self`), and it gives back the pair
  `(G, M)` and the element `ℓ` (`self_eval`). The other elements of `𝓔_M(G)`, the set
  `𝓔⁰_M(G)`, have strictly smaller `dimension` (`dimension_lt`). This holds for the dimension of
  the group: an endoscopic group `G'` of `G` other than `G` itself has `Ĝ' = Cent(s, Ĝ)⁰` with `s`
  not central in `Ĝ`. The absolute rank does not decrease, since `Ĝ'` contains a maximal torus of
  `Ĝ`.

## The functions

- `stableFunction p ℓ` is `s^G_M(ℓ)`, defined as in Arthur's proof (p. 105). It is `0` unless `G`
  is quasisplit and `V` contains `V_ram(G)`. Otherwise it is defined by recursion on `dimension`:
  `s^G_M(ℓ) = r^G_M(ℓ) - Σ_{G' ∈ 𝓔⁰_M(G)} ι_M(G, G') s^{G̃'}_M(ℓ)`. Arthur defines `s^G_M` only for
  quasisplit `G`; the value `0` for other `G` is a convention of this module, and no statement
  uses it.
- `endoscopicExpression p m ℓ'` is the right-hand side `Σ_{G' ∈ 𝓔_{M'}(G)} ι_{M'}(G, G')
  s^{G̃'}_{M̃'}(ℓ')` of (8.2), which Arthur denotes `r^{G,E}_M(ℓ')`.
- `LocalModel p m` connects the pair `p` and the datum `m` with the reduction to one place. It
  consists of data `model : UnramifiedLeviSplitting` for `M` and `M'`, the ambient group `top`
  among its Levi subgroups, and the nonempty finite set `places` standing for `S ∖ V`. A surjection
  `toDatum` onto `L((M')^V_S)` matches the model's functions for `top` with (8.1) and with
  `endoscopicExpression` (`transferred_eq`, `endoscopic_eq`). The model also carries the two
  splitting formulas and the local inputs at every place, in the form of
  `UnramifiedLeviSplitting.SingleInputs`.

## The statement

`UnramifiedLeviTransferStatement` says, for every `X : UnramifiedLeviSystem`:

1. `s^G_M` vanishes unless `V` contains `V_ram(G)`.
2. For quasisplit `G` with `V ⊇ V_ram(G)`, (8.2) holds for the datum `M' = M`:
   `r^G_M(ℓ) = r^{G,E}_M(ℓ)`.
3. On quasisplit pairs, `s^G_M` is the only function with properties 1 and 2. This is Arthur's
   remark at the start of the proof that "the required function is uniquely determined by (8.2)".
4. For every elliptic endoscopic datum `M'` of `M` with a local model, (8.2) holds for every
   `ℓ' ∈ L((M')^V_S)`.
5. If `M'` ramifies at a place of `S ∖ V`, the endoscopic expression vanishes. With part 4,
   `r^G_M(ℓ)` then vanishes, which is the first case of Arthur's proof (p. 106).

Arthur assumes `V ⊇ V_fund(G)` for (8.2). In part 4 that assumption enters only through the local
model. At a place where `M'` is unramified, the local input `SingleInputs.fundamental` is the
generalized fundamental lemma (Conjecture 5.1 of STF I, §5). Arthur's Assumption 5.2 (recalled on
p. 103) makes it hold at every place outside a finite set `V_fund(G)` that contains `V_ram(G)`, so
`V ⊇ V_fund(G)` makes it available at every place of `S ∖ V`.
