# Frames of line bundles as multiplicative torsors

`Langlands.Ngo.Hitchin.gmFrameStatement` proves `GmFrameStatement`
(module `GmFrames`) by constructing `GmFrame.gmFrameEquivalence`, an instance
of `GmFrameEquivalence` built from the torsor of frames of a line bundle. This
is the identification of invertible modules with $\mathbb G_m$-torsors used in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.4.1 and §5.1, for an
arbitrary scheme $Y$.

The fields are supplied as follows.

- `equiv Y` is `(frameFunctor Y).asEquivalence`. The frame functor of
  `GmFrameTorsor` sends $L$ to the torsor whose points over $t : T \to Y$ are
  the isomorphisms $t^*\mathcal O_Y \simeq t^*L$. It is faithful and full
  (`GmFrameEquivalence`) and essentially surjective (`GmFrameEssSurj`), so it
  is an equivalence (instance `GmFrame.isEquivalence`).
- `frame L T` is `frameEquiv L T`, the bijection between points of the frame
  torsor and frames. `restrict`, `scalar` and `map` are `frameEquiv_comp`,
  `frameEquiv_smul` and `frameEquiv_map` (`GmFrameTorsor`).
- `pullIso f` is the natural isomorphism `pullIso f` of `GmFramePull`.
- `product`: let $E$ be the equivalence and $L_P$, $L_Q$ the line bundles
  $E^{-1}(P)$, $E^{-1}(Q)$. The counit gives arrows $P \to X_{L_P}$ and
  $Q \to X_{L_Q}$ to frame torsors, so `nonempty_productHom`
  (`GmFrameProduct`) gives an arrow $D.Q \to X_{L_P \otimes L_Q}$ from the
  contracted product. Applying $E^{-1}$ and the unit yields an isomorphism
  $E^{-1}(D.Q) \simeq L_P \otimes L_Q$ of line bundles. Hence the class of
  $E^{-1}(D.Q)$ is that of the tensor product, which is the sum of the classes
  by `LineBundle.classOf_tensor` (with
  `Langlands.Scheme.Modules.pullbackTensorComparisonIsIso`), and
  `LineBundle.classOf_eq_iff_iso` concludes.
