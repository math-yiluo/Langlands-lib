# Basic facts for the projection of an auxiliary lift

This module collects four general facts used in the proof of
`AuxiliaryProjectionStatement` (in `AuxiliaryProjection.lean`), together with two
identities for an auxiliary datum `E : Auxiliary θ φ`, where $\pi : J \to H$ has
central torus kernel $C$. Composition is written as for functions: $g \circ f$ is
`f ≫ g`.

## Results

- `exists_smooth_fixedModel`: over a field $F$ of characteristic zero, if $G$ is affine
  and locally of finite type, then the fixed subgroup functor of any endomorphism
  $f : G \to G$ is represented by a closed subgroup $i : Z \to G$ with $Z$ smooth and
  affine. The Library's `endomorphismFixedSubgroup_isClosedRepresentable` gives a
  closed representing subgroup. Closed immersions are affine and of finite type, so
  $Z$ is affine and locally of finite type over $F$. Cartier's theorem in the form
  `affineCartierSmooth` then makes $Z$ smooth.
- `hom_eq_of_baseChange`: two homomorphisms $f, g : H \to G$ of group schemes over
  $S$ agree once their base changes along a flat surjective $b : S' \to S$ agree. For a
  point $x$ of $H$ with values in $T$, the projection $T \times_S S' \to T$ is flat and
  surjective, so it is an epimorphism (`Flat.epi_of_flat_of_surjective`). The
  pulled-back point is a point of the base change, and its images under the two base
  changes are equal. So $f \circ x$ and $g \circ x$ agree after composing with this
  epimorphism, and `hom_ext_points` concludes.
- `isCentral_comp_innerIso_hom`: if $i : H \to G$ is central, then
  $\operatorname{int}(g) \circ i = i$ for every base point $g$ of $G$. Pointwise,
  $g\,i(x)\,g^{-1} = i(x)$ because $i(x)$ lies in the centre.
- `isCentral_comp_hom_of_geometricallyInner`: over a field $F$, a central
  $i : C \to J$ is fixed by every geometrically inner automorphism $\varphi$ of $J$.
  Over the algebraic closure, $\varphi$ becomes $\operatorname{int}(t)$, which fixes the
  central base change of $i$ by the previous item (`IsCentral.baseChange`). The field
  extension $F \to \bar F$ is flat and surjective on spectra (`fieldExtension_fpqc`), so
  `hom_eq_of_baseChange` descends the equality.
- `Auxiliary.adjointAt_hom_comp_π`: the projection intertwines the twisted adjoint
  actions, $\pi \circ \operatorname{Ad}_\varphi(P) =
  \operatorname{Ad}_\theta(\pi(P)) \circ \pi$, where `adjointAt φ P` is $\varphi$ followed by
  conjugation by $P$. This follows from `E.intertwines` ($\pi \circ \varphi = \theta \circ
  \pi$) and `innerIso_hom_comp` ($\pi \circ \operatorname{int}(P) =
  \operatorname{int}(\pi(P)) \circ \pi$).
- `Auxiliary.i_comp_adjointAt_hom`: the twisted adjoint action at any point is trivial
  on the central torus, $\operatorname{Ad}_\varphi(P) \circ E.i = E.i$. This holds
  because $E.i$ is central and $\varphi$ is geometrically inner (`E.innerUp`), by the
  two centrality items above.
