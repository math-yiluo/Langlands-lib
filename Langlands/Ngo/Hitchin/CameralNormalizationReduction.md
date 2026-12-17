# Generic regularity on fibres and simultaneous cameral normalization

The construction in `Langlands.Ngo.Hitchin.CameralNormalizationReduction`
relates the open `genericallyRegular` to the fibre condition in
`IsGenericallyEtaleCurveCover`. It gives a reduction of
`CameralNormalizationStatement` to `RelativeEquivariantNormalizationStatement`.

## The regular locus on a fibre

Let $X$ and $A$ be schemes over $B$ and write $x:A\times_B X\to A$ for
`projection X A`. A parameter $a:A\times_B X\to C$ over $X$ and an open
$R\subset C$ determine the open $V=a^{-1}(R)$. For $s\in A$,
`regularOpenFiber X rs a s` is the inverse image of $V$ under the canonical
map $x^{-1}(s)\to A\times_B X$ from the scheme fibre over $\kappa(s)$.

When $X\to B$ is smooth, `genericallyRegular` is the open image $x(V)$.
`mem_genericallyRegular_iff_nonempty_regularOpenFiber` identifies membership
of $s$ in that image with nonemptiness of the fibre open. In both directions
`Scheme.Hom.range_fiberι` identifies the image of the fibre map with the
set of points above $s$. This argument requires no rational point on the
fibre.

If $X\to B$ is also geometrically connected, then $x$ has the same two
properties by base change. The theorem
`geometricallyIntegral_of_smooth_geometricallyConnected` makes its fibres
geometrically integral. Each fibre is therefore nonempty and irreducible,
so its open is nonempty exactly when dense. This gives
`mem_genericallyRegular_iff_dense_regularOpenFiber`.

## The cover and the moduli problem

Assume in addition that $X\to B$ is projective and smooth of relative
dimension one, and that $x(V)=A$. The theorem
`cameralCover_isGenericallyEtaleCurveCover` applies to any finite flat
surjection $\pi:T\to C$ over $X$ that is étale over $R$.
`StacksIsProjective.pullback_fst` gives projectivity of $x$ and
`smoothPureDimension.2` gives pure dimension one on its residue-field
fibres. Geometric connectedness supplies nonemptiness as well. The cameral
cover is the pullback of $\pi$ along $a$, hence finite, flat and surjective.
`CameralReducedProof.etale_restrict_pullbackSnd` gives étaleness over $V$.
The density criterion above works on every fibre with this single open.

For `cameralNormalization_of_relativeEquivariantNormalization` take
$B=\operatorname{Spec} k$ for a field $k$ and $A$ of finite type over $k$.
First restrict $a$ to the generically regular open $U\subset A$.
`genericallyRegular_regularParameter` now gives the image condition
for the curve family over $U$, so the cover theorem applies. The scheme
$A$ is Noetherian by local finite type over $k$ and quasi-compactness.
Its open $U$ is locally Noetherian and quasi-compact, hence Noetherian.
The structure map of $U$ is locally of finite type by composition with
an open immersion, and quasi-compact by Noetherianity.

The group scheme $W$ pulls back along $U\times_k X\to X$ to a finite
étale group scheme. Invariance of $\pi$ gives its action `cameralAction`
on the cover by `SchemeAction.invariantPullback`. Applying the assumed
relative equivariant normalization theorem gives $p:N\to U$ and the
universal object, with separatedness, local finite type, quasi-compactness
and the bijection on geometric points. The definition of
`CameralNormalization` uses precisely that relative action, so the same
object has the required universal property on all test schemes. Composing
$p$ with $U\to\operatorname{Spec} k$ gives finite type over $k$.

This is a deduction from the two moduli formulations in the Library.
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §5.2, Proposition 5.2.1, pp. 92–93, treats the Hitchin parameter
and the Weyl action using an auxiliary moduli problem. The deduction here
allows arbitrary finite type parameter schemes and uses the relative
representability assertion as an explicit hypothesis. The registered source
is `ngo-2010-fundamental-lemma-published`, PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
