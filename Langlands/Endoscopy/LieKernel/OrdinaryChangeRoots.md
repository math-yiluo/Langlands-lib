# Pulling back root values in ordinary diagrams

`LieTrace.chartValue` isolates the differential used for root evaluations in `WeilRootChangeStatement`. For a rational Lie coordinate $t$ on a commutative group scheme $T$ and a geometric character $\alpha$ of $T_K$, extend $t$ to $K$ and use the base change equivalence to view it as an infinitesimal point of $T_K$. The coefficient of the dual number parameter after applying $\alpha$ is `chartValue t α`. For an isomorphism $a:T\to U$ of affine commutative group schemes with $da(t)=u$, `chartValue_pullback` gives

\[
 (d(a^*\alpha))(t)=(d\alpha)(u).
\]

The proof commutes base change with the Lie map and then uses `Lie.characterValue_comp` before extracting the coefficient.

Two root set identifications explain which values enter a comparison on the target torus. Work over a separable closure, with connected reductivity for the two groups in each identification.

* For `ImageAt.roots_iff`, assume `C.CarriesRoots`. A character of the target torus pulls back along $a$ to an $H$ root precisely when it lies in `rootFinsetFrom`. The extra requirement in this finite set is that the character is an $S$ root. Express the $H$ root using the pinned torus and the conjugation in the admissible embedding. `C.CarriesRoots` supplies a pinned $S$ root. Its transport has the prescribed pullback by `ImageAt.root_pullback`, so injectivity identifies it with the original character.
* For `Diagram.roots_iff`, assume also that the geometric field is algebraically closed. Pullback along $b$ identifies all $S$ roots on the target torus with the $G$ roots on the source torus. Compose the algebraic isomorphism representing the twist with conjugation by the image of the diagram lift. The pointwise diagram equation gives a commuting square of group schemes by `baseChange_map_eq_comp_innerIso`. Apply `roots_image_of_transport` to the square and pass to finite root sets.
