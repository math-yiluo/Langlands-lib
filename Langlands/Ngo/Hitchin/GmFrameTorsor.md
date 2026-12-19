# The torsor of frames of a line bundle

For a line bundle $L$ on a scheme $Y$, this module constructs the fppf
$\mathbb G_m$-torsor of frames of $L$: its points over $t : T \to Y$ are the
isomorphisms $t^*\mathcal O_Y \simeq t^*L$ in the Picard groupoid, with a unit
acting by precomposition with multiplication by that unit. This is the
standard torsor of frames, constructed over an arbitrary scheme; it provides
the comparison of invertible modules with $\mathbb G_m$-torsors specified in
`GmFrames` (Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.4.1 and
§5.1).

## Frames and scalars

- `framePresheaf L` is the presheaf on schemes over $Y$ of morphisms
  $t^*\mathcal O_Y \to t^*L$, namely
  `PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial Y)) L`
  followed by a universe lift (the torsor framework uses presheaves valued in
  `Type (u + 1)`).
- `scalar T g` is the automorphism `PicardGroupoid.unitHomEquiv` of
  $t^*\mathcal O_Y$ given by the unit `Gm.pointsEquiv Y T g` of a point
  $g$ of $\mathbb G_m$. `scalar_one`, `scalar_mul` and `scalar_naturality`
  (compatibility with restriction, via `PicardGroupoid.pullHom_unitHomEquiv`
  and `Gm.pointsEquiv_naturality`) make `frameAction L` a
  `PresheafTorsor.Action` of $\mathbb G_m$. Simple transitivity holds because
  two frames $x, y$ over $T$ differ by the automorphism $x^{-1} \circ y$ of
  $t^*\mathcal O_Y$, which is multiplication by a unique unit.
- The general lemmas `pullHom_comp` and `pullHom_map` describe the restriction
  maps of presheaves of morphisms of a pseudofunctor on composites and on pulled
  back arrows; `unitHomEquiv_one` and `unitHomEquiv_mul` record that
  `PicardGroupoid.unitHomEquiv` sends $1$ to the identity and $ab$ to the
  composite of the automorphisms of $a$ and $b$.

## Representability

`isSheaf_framePresheaf` shows that frames form a Zariski sheaf, since the Picard
pseudofunctor is a prestack. Over each chosen trivializing open $U$ of $L$
(`LineBundle.trivializingOpen`), `localFrame` is the frame given by the local
trivialization `LineBundle.localTrivialization`. A section $\sigma$ over
$j : U \to Y$ of a presheaf with a simply transitive $\mathbb G_m$ action gives
`localRepresentation`: the restricted presheaf is represented by
$\mathbb G_{m,U}$, a point $g$ going to $g \cdot \sigma$ (`orbitEquiv`,
`gmPointsTransfer`). As $\mathbb G_{m,U}$ is smooth, affine and surjective over
$U$ (`surjective_gm`), this is a `PresheafTorsor.SmoothAffineModel`
(`localModel`). `frameModel L` glues these local models over the open cover
`trivCover L` with `PresheafTorsor.SmoothAffineModel.zariskiGlue`.

`frameTorsor L` is the torsor realized from `frameAction L` and this
representation, and `frameEquiv L T` is the resulting bijection between points
of `frameTorsor L` over $T$ and frames over $T$. It is compatible with
restriction (`frameEquiv_comp`) and with scalars (`frameEquiv_smul`).

## Functoriality

`representedMap` turns a natural transformation of represented presheaves into
a morphism of representing objects (`representedMap_spec`), and `realizeHom`
turns an equivariant one into a morphism of realized torsors, with
`realizeHom_spec`, `realize_hom_ext`, `realizeHom_id` and `realizeHom_comp`.
For an arrow $v : L \to M$, postcomposition with $t^*v$ (`postcomp`) is
equivariant (`postAction`). This defines the functor
`frameFunctor Y : PicardGroupoid Y ⥤ GmTorsor Y`, and `frameEquiv_map` states
that its value on $v$ acts on frames by postcomposition with the pullback of $v$.
