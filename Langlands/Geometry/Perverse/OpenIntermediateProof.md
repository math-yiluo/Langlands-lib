# Intermediate extension on an open subscheme

`Langlands.Geometry.Perverse.openIntermediate` proves
[`OpenIntermediateStatement`](OpenIntermediate.md). Let $j:U\hookrightarrow X$
be an open immersion, with $X$ of finite type over a finite field or its
algebraic closure and $\ell$ different from the characteristic.

## The abelian structures

In `abelianMiddle`, [`hasMiddleCut`](MiddleTruncationProof.md) at zero
supplies the input for [`middleTStructure`](TStructureProof.md).
`abelianHeartFullSubcategory` gives an abelian structure on its heart.
The scheme $X$ is Noetherian, so $U$ is topologically Noetherian and $j$
is quasi-compact. Thus the construction applies to both schemes. Using
these explicit abelian structures ensures that the zero morphisms in the
abelian argument agree by definition with those in the full subcategories
of bounded constructible complexes.

## The normalized image

[`openHeart`](OpenHeartProof.md) supplies a proof $h$ of `PreservesHeart`
and adjunctions $L\dashv J\dashv R$ for $J=$ `restrictHeart ℓ j h`,
the restriction of derived pullback. Write $\eta$ for the invertible unit
of the first adjunction and $\varepsilon$ for the invertible counit of
the second. Apply [`intermediateExtension`](IntermediateExtensionProof.md)
with precisely these functors and adjunctions. It gives $I$ from the
heart on $U$ to the heart on $X$, together with an objectwise epimorphism
$\pi:L\to I$ and an objectwise monomorphism $\iota:I\to R$ satisfying
$$
\varepsilon_Y\circ J(\iota_Y\circ\pi_Y)\circ\eta_Y=1_Y.
$$
This presents $I$ as the image of the canonical comparison. The proof
retains these maps and the full `IsIntermediateExtension` conclusion in
`IsOpenIntermediate`. In particular $JI\simeq 1$, $I$ is fully faithful,
and $I$ preserves simple objects. Its values have no nonzero maps to or
from objects killed by restriction. Any object $K$ with this property
is isomorphic to $I(JK)$. For $JK\ne 0$, simplicity of $K$ is equivalent
to this property together with simplicity of $JK$.
