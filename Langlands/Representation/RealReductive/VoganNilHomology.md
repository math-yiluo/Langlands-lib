# Nilradical homology and the first derived degree

This internal test concerns the cohomologically induced summands in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. The input is the determinant twist `standardInput` of
a Levi module $W$. The use of the composite pair map `standardMap` is
motivated by `isStandardInduction_iff_derived` in `VoganStandardComposite`.

For an ambient test module $X$, `standardResolution` restricts $X$ to the
intermediate pair and takes the parabolic projective resolution from
`VoganParabolicResolution`. Its augmentation targets the restriction of $X$
along `standardMap`. The nilradical is a stable ideal of the parabolic pair.
We define `nilComplex` by taking its coinvariants on this resolution and
`nilHomology` to be the homology of that complex. The ideal acts trivially
on the standard input since both the Levi projection and the determinant
differential vanish on it, the latter by `nilDifferential_nil`.

Let $I$ be an injective resolution of the standard input and $J$ its termwise
right adjoint along `standardMap`. Suppose $J$ is exact below $n$ and $Y$
represents its degree $n$ cohomology. A nonzero pair map from $X$ to $Y$
gives a nonzero class of maps from the restricted $X$ into $I$ by
`IsRightAdjointComplex.first_class`. Projectivity and `class_of_injective`
turn this into a nonzero class of maps from `standardResolution` into the
standard input.

Suppose for each $m<n$ there is a chain endomorphism of `nilComplex` sending
$m$-cycles to boundaries and fixing all maps from its degree $n$ term into the
standard input by precomposition. Then `first_nilHomology` gives a nonzero
pair map from `nilHomology` in degree $n$ into that input. This follows from
`HasNonzeroClassTo.homology` and the trivial ideal action above. In degree
zero the hypothesis on chain endomorphisms is empty.
