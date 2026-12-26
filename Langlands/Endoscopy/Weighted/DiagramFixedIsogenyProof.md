# The fixed-to-quotient isogeny and its Lie inverse: proof

`Langlands.Endoscopy.Weighted.diagramFixedIsogeny` proves
`DiagramFixedIsogenyStatement` from the module
`Langlands.Endoscopy.Weighted.DiagramFixedIsogeny`. The setting is that
of Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.3, and
of the conjugated map (2) in *L’endoscopie tordue n’est pas si tordue*,
§5.9(ii). Let \(F\) have characteristic zero, let \(T,U,W\) be tori over
\(F\), let \(\alpha\) be an automorphism of \(T\) with \(\alpha^n=1\) for
some \(n>0\), let \(w:W\to T\) be the neutral fixed group of \(\alpha\),
and let \(q:T\to U\) be surjective on points over the separable closure
\(K\) of \(F\) with kernel \(\{y\,\alpha(y)^{-1}\}\) there. The proof
works with schemes over \(F\) and descends a morphism along \(q\). It
does not go through a statement that \(q\) is a geometric quotient.

Write \(a\) for \(\alpha\) viewed as an endomorphism of the commutative
group scheme \(T\), and \(N=\sum_{i<n}a^i\) for `diagramTorusNorm`.
Composition and sums are those of homomorphisms of commutative group
schemes (`CommGroupScheme`), so composition is additive on both sides.

## Formal part

* `comp_norm`: from \(a^n=1\), the sum is reindexed to give
  \(a\circ N=N=N\circ a\).
* `fixed_comp` and `mono_of_connectedFixed`: the predicate
  `IsConnectedFixed` gives \(\alpha\circ w=w\), and the underlying
  morphism of schemes of \(w\) is a monomorphism (an open immersion into
  a closed subgroup).
* `formal`: suppose \(a\circ w=w\), \(q\circ a=q\), \(N=w\circ N''\) and
  \(r\circ q=N''\). Then \(w\circ r\circ q=N\). Also
  \(w\circ r\circ q\circ w=N\circ w=n\,w\), and cancelling the
  monomorphism \(w\) gives \(r\circ q\circ w=[n]_W\). Similarly
  \(q\circ w\circ r\circ q=q\circ N=n\,q\), and cancelling the
  epimorphism \(q\) gives \(q\circ w\circ r=[n]_U\). The cancellations
  are `cancel_mono'` and `cancel_epi'`.

## Factoring the norm through the fixed group

`factor` shows that a homomorphism \(g:P\to T\) from a connected group
with \(\alpha\circ g=g\) factors through \(w\). It compares the closed
subgroup \(C\) in `IsConnectedFixed` with the smooth fixed subgroup \(H\)
from `exists_smooth_fixed`. Both represent the fixed subgroup functor,
so they are isomorphic. Then \(g\) lifts to \(H\). Over a field the open
immersion \(W\to H\) is also closed, and its image is the identity
component by `IdentityComponent.range_eq_identitySet`. Since \(P\) is
connected, the lift lands in that image by
`IdentityComponent.range_subset_identitySet`. `FiniteEtaleImage.liftOver`
then factors it through \(W\), and the factorization is a homomorphism
because \(w\) is a monomorphism. The image of \(N\) is fixed by
\(\alpha\) because \(a\circ N=N\), so \(N=w\circ N''\).

## The quotient over the separable closure

The base change to \(K\) is `CommGroupScheme.baseChange`, and over \(K\)
the tori \(T_K,U_K\) are split
(`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`).
Rational points of \(T_K\) are identified with \(K\)-points of \(T\) by
`GaloisPointComparison.baseChangeCoeffEquiv`, compatibly with
homomorphisms (`baseChangeCoeffEquiv_map`). The hypothesis on \(q\)
therefore says that \(q_K\) is surjective on rational points and that its
kernel there is the image of \(1-a_K\). The point formula `difference`
gives \((1-a_K)(x)=x\,a_K(x)^{-1}\).

* A homomorphism of split tori is determined by its rational points
  (`zero_of_points`, from `IsSplitTorus.hom_ext_kpoints`), so
  \(q_K\circ(1-a_K)=0\) as a map \(T_K\to U_K\).
  `MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective`
  descends this to \(q\circ(1-a)=0\), that is, \(q\circ a=q\).
* The private lemma
  `Langlands.Geometry.Building.surjective_of_surjective_rationalPoints`
  of `ZeroPlusProof` turns surjectivity on rational points into
  surjectivity of \(q_K\). The base change \(K/F\) is faithfully flat and
  quasi-compact (`fieldExtension_fpqc`), and the base-change square is
  Cartesian (`baseChange_isPullback`), so `MorphismProperty.of_isPullback_of_descendsAlong`
  makes \(q\) surjective.
  Then `IsTorus.flat_of_surjective_hom` makes \(q\) flat and
  `IsTorus.epi_of_surjective_hom` makes it an epimorphism. Since \(U\)
  is locally noetherian and both tori are of finite type over \(F\),
  \(q\) is locally of finite presentation.

## The norm kills the scheme kernel

`kernel_comp_eq_zero` works over an algebraically closed field of
characteristic zero. Let \(q:A\to C\) be a homomorphism of split tori,
\(d\) an endomorphism with \(q\circ d=0\), and \(N\) an endomorphism with
\(N\circ d=0\). Suppose every rational point of \(\ker q\) is \(d(y)\) for
some \(y\). The kernel is affine and of finite type, hence smooth by
Cartier's theorem (`affineCartierSmooth`) and so reduced
(`SmoothReducedProof.isReduced_of_smooth_over_field`). The lift
\(A\to\ker q\) of \(d\) is surjective on rational points, hence
surjective. Then `ext_of_isDominant_of_isSeparated` shows that
\(N\circ\iota\) vanishes, where \(\iota\) is the kernel inclusion,
because it vanishes after the dominant lift.

This lemma is applied to \(q_K\) with \(d=1-a_K\). Here \(N\) is base
changed from \(F\). The identity \(N\circ a=N\) from `comp_norm` gives
\(N\circ(1-a)=0\). Descending
along `baseChange_map_injective` gives \(N\circ\iota=0\) for
\(\iota:\ker q\to T\) over \(F\). Since \(w\) is a monomorphism,
\(N''\circ\iota=0\).

## Descent and the identities

Since \(q\) is flat, surjective and locally of finite presentation, and
\(N''\) kills its kernel, `FppfHomDescent.hom` gives \(r:U\to W\) with
\(r\circ q=N''\) (`FppfHomDescent.fac`). Then `formal` gives the three
identities `norm`, `left` and `right` of `DiagramNormInverse`.

## Lie algebras

`lieHom` packages `Lie.targetMapLinear` as an additive map on
homomorphisms of commutative groups. With `lie_comp`, `lie_id` and
`lie_nsmul_id`, the identities `left` and `right` give
\(dr\circ df=n\) and \(df\circ dr=n\) for \(f=q\circ w\). Since \(n\) is
invertible in \(F\), \(j=n^{-1}dr\) is a linear equivalence
\(\mathfrak u(F)\to\mathfrak w(F)\) with inverse \(df\). This gives
`forward` and `inverse`. For `average`, the identity `norm` gives
\(dw(n\,j(dq(X)))=d(w\circ r\circ q)(X)=dN(X)=\sum_{i<n}d(\alpha^i)(X)\).

## The central isogeny

`isFinite_nsmul` shows that \([n]_W\) is finite. Over \(K\) the torus
\(W_K\) is split, and multiplication by \(n\) is injective on its
character and cocharacter lattices, which are torsion free
(`TorusAnisotropicPart.torsionFree_characterLattice`, `nsmul_injective`). So it is an
isogeny by `splitTorusIsogenyOfLatticeMaps`. Finiteness descends along
\(K/F\) by `MorphismProperty.of_isPullback_of_descendsAlong`. Since
\(r\circ f=[n]_W\) is finite and \(r\) is separated (its source and
target are affine), \(f\) is finite (`IsFinite.of_comp`).
`isIsogeny_of_isFinite_of_finrank_eq` makes \(f\) an isogeny, with the
equality of Lie dimensions coming from \(j\). The kernel of \(f\) is
central because \(W\) is commutative (`isCentral_to_commGroupScheme`).
Finally, \(f\) is locally of finite presentation because it is finite
and its target \(U\) is locally noetherian.
