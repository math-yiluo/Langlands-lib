# Frames of pulled-back line bundles

For $f : Z \to Y$, this module constructs `pullIso f`, a natural isomorphism
between `PicardGroupoid.pullback f ⋙ frameFunctor Z` and
`frameFunctor Y ⋙ GmTorsor.pull f`: the frame torsor of $f^*L$ is the pullback
of the frame torsor of $L$, with the acting group changed along
`Gm.baseChangeIso f`. Mathematically, a frame of $f^*L$ over $t : T \to Z$ is
an isomorphism $t^*\mathcal O_Z \simeq t^* f^* L$, which is the same as a frame
of $L$ over $f t$ after the identifications $t^*\mathcal O_Z \simeq
(ft)^*\mathcal O_Y$ and $t^*f^*L \simeq (ft)^*L$.

## Generic lemmas

For a pseudofunctor $F$: `presheafHomPrecomp e N` precomposes the presheaf of
morphisms into $N$ with the pullbacks of $e : M' \to M$.
`overMapCompPresheafHomIso_inv_app` computes the inverse of the restriction
comparison `overMapCompPresheafHomIso` of presheaves of morphisms as
conjugation by the composition isomorphisms `mapComp'`, and
`overMapCompPresheafHomIso_inv_app_comp` records its compatibility with
postcomposition by the pullback of an arrow.

`pullback_smul_transpose` states that under the adjunction
`Over.mapPullbackAdj b`, the action of a point $h$ of the base-changed group on
a pulled-back torsor transposes to the original action of the point
`baseChangePointsEquiv b G T h` of $G$.

## The comparison

- `trivialPull f` is the isomorphism $f^*\mathcal O_Y \simeq \mathcal O_Z$
  (`LineBundle.pullbackTrivialIso`).
- `pullFrames f L` sends a frame $s$ of $f^*L$ over $T$ to the frame of $L$
  over $(\text{Over.map } f)\,T$ obtained by precomposing with the pullback of
  `trivialPull f` and conjugating by the composition isomorphisms
  (`pullFrames_app`). It commutes with scalars (`pullFrames_scalar`, using
  `unitHomEquiv_comm`) and with arrows of lines (`pullFrames_map`).
- `pullRep f L` represents the frames of $L$ over the composites by
  `(Over.pullback f).obj (frameTorsor L).X`, composing the adjunction bijection
  with `frameRep L`. Its scalar compatibility is `pullRep_smul`, which uses
  `FppfTorsor.changeGroup_smul`, `pullback_smul_transpose` and
  `Gm.baseChangeUnitsEquiv_baseChangeIso_inv`.
- `pullMap f L` is the scheme map induced by `pullFrames f L`
  (`representedMap`), and `pullMap_equivariant` shows that it is equivariant
  for $\mathbb G_{m,Z}$. `pullComponent f L` is the resulting arrow of torsors,
  an isomorphism since torsors form a groupoid.
- `pullComponent_naturality` is naturality in $L$, deduced from
  `pullFrames_map` and `frameEquiv_map` (`pullRep_down`, `pullRep_map`,
  `pullComponent_naturality_aux`).

`pullIso f` assembles the components with `NatIso.ofComponents`.
