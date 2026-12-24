# The embeddings `T̂ → Ĝ` of two admissible choices are conjugate under `Ĥ`

Module `Langlands.Endoscopy.TransferFactor.WeilDualTorusConjugacy`, namespace
`Langlands.Endoscopy.TransferFactor`. It proves auxiliary lemmas and states no new Prop. One of
them, `Weil.exists_conj_dualTorus_of_isQuasiSplitChoice`, takes
`Cover.PinnedDualGroup.SimpleTitsExistsStatement` as an explicit hypothesis.

## Mathematical background

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271. Their transfer factor uses an embedding `T̂ → Ĝ` of the dual torus. It is built from the
dual torus of `H` through an admissible isomorphism of tori. In the Library, the field
`IsQuasiSplitChoice.dualTorus_eq` of an admissible choice `c` says:

* `c.dualTorus t = jH (t ∘ f_* ∘ e_H)`, where `f = c.embedding : T_H → T`;
* `e_H` is an isomorphism of the pinned torus `T̄_H` of `H` onto `T_H` (over `K`), and
  `IsConjugatingIso` says it is conjugation by a point of `H(K)`;
* `cocharacterTransport dH e_H f` is the induced map `f_* ∘ e_H` on cocharacters.

Two choices of `e_H` differ by an element of the normalizer of `T̄_H`. That element acts on
`T̄_H` through the Weyl group of the root datum of the pinning. When the simple coroots of `Ĥ` have
dual simple Tits elements, the Weyl group acts on `jH(T̂_H)` by conjugation by elements of `Ĥ`.
So the two embeddings `T̂ → Ĝ` are conjugate under `Ĥ`. The standard fact used here is that Tits
representatives of Weyl elements exist in a dual group.

## Contents

* `IsDualSimpleTitsElement.mem` from `DualSimpleUniqueness` puts a dual simple Tits element
  `x_i(1) u(-1) x_i(1)` in the dual group `grp`. All three factors are images of root
  homomorphisms into `grp`.
* `exists_conj_weylDual`: if every simple coroot of a base `b` has a dual root homomorphism and a
  dual simple Tits element, then for every Weyl group element `ω` there is `g` with
  `(g, 1) ∈ grp` and `g j(t) g⁻¹ = j(weylDual P ω t)` for all `t`.
  *Proof.* By induction on a word for `ω` in the simple reflections of `b`
  (`Langlands.Group.RootBase.exists_list_length_eq`), `g` is the product of the simple Tits
  elements along the word. Each one acts on `j(T̂)` by its simple reflection, which is the last
  clause of `IsDualSimpleTitsElement`.
* `exists_weyl_cocharacterTransport`: for two conjugating isomorphisms `e`, `e'` and any
  `f : T_H → T` there is a Weyl element `ω` of the root datum of the pinning of `H` with
  `cocharacterTransport dH e f ν = cocharacterTransport dH e' f (ω ν)` for all cocharacters `ν`.
  *Proof.* `isNormalizingPoint_of_isConjugatingIso` makes `e ≫ e'⁻¹` the conjugation by a point
  normalizing the pinned torus. `StarActionIndependence.exists_weyl_of_isNormalizingPoint` gives a
  Weyl element `w` acting on characters as precomposition with it. The private lemma
  `coweightMap_eq_comp_of_weightMap` turns this into the action on cocharacters by perfect
  pairing.
* `exists_conj_comp_cocharacterTransport`: under the hypotheses of `exists_conj_weylDual` for the
  dual torus `jH` and the simple root homomorphisms `xH` of the pinning of `H`, the embeddings
  `t ↦ jH(t ∘ f_* ∘ e)` and `t ↦ jH(t ∘ f_* ∘ e')` are conjugate by an element `g` with
  `(g, 1) ∈ grp`. It combines the two previous lemmas, with `g` the inverse of the element given by
  `exists_conj_weylDual` for `ω`.
* `Weil.exists_conj_dualTorus_of_isQuasiSplitChoice`: assume
  `Cover.PinnedDualGroup.SimpleTitsExistsStatement` and `Weil.IsQuasiSplitTransferData` for the
  fixed data. Let `c` be an admissible choice, and let the choice obtained from `c` by replacing
  `sT`, `base`, `baseH`, `dualTorus`, `rootHom` and `rootHomH` also be admissible. Then there is
  `g` with `(g, 1) ∈ D.group` and `dualTorus t = g · c.dualTorus t · g⁻¹` for all `t`.
  *Proof.* The field `dualH` of `Weil.IsQuasiSplitTransferData` gives a
  `Cover.PinnedDualGroup` `Ĥ` on `D.group` with torus embedding `jH` and root embeddings `xH`.
  Its simple root embeddings are dual root homomorphisms (`Cover.PinnedDualGroup.isDualRootHom`).
  `SimpleTitsExistsStatement`, applied to `Ĥ`, gives their simple Tits elements. The two fields
  `dualTorus_eq` give `e_H` and `e_H'`. `exists_conj_comp_cocharacterTransport` then gives `g`.
  The choices change neither `c.embedding` nor `jH`.
