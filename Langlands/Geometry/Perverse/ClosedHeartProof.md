# Proof of simplicity under closed direct image

`closedHeart` proves [`ClosedHeartStatement`](ClosedHeart.md) for a closed
immersion $i:Z\hookrightarrow X$ with $X$ of finite type over a finite
field or its algebraic closure and $\ell$ invertible. The bounds of
[`closedImage`](ClosedImageProof.md) at zero give the direct image
`pushHeart` on perverse sheaves. Full faithfulness of derived direct image
restricts to the hearts, which are full subcategories.
The functor preserves zero maps by the derived adjunction. The middle
t-structure obtained from `hasMiddleCut` at zero gives the abelian
structure on the target heart.

If $K$ is supported on the closed set then the unit is an isomorphism
$K\simeq Ri_*Li^*K$ by `closedSupport_subset_iff_isIso`. Both middle
bounds are reflected by $Ri_*$, so $Li^*K$ is in the heart. Conversely,
the unit is invertible on objects isomorphic to direct images because
the right adjoint is fully faithful. This proves the asserted description
of the essential image. By the open complement test and the identification
of zero objects in the heart, that image is the kernel of restriction
to the open complement. Restriction preserves monomorphisms since it has
a left adjoint on the hearts by [`openHeart`](OpenHeartProof.md). Thus a
subobject of an object in the essential image restricts to a subobject of
zero and also belongs to the essential image.

The lemma `simple_iff_of_subobjects` treats the categorical step. Let $I$
be fully faithful, preserving zero maps, with abelian target and essential
image closed under subobjects. For a monomorphism $f$, identify the kernel
of $I(f)$ with an object of the image. Its inclusion then corresponds to
a map killed by $f$, hence zero, proving $I(f)$ monic. This gives reflection
of simplicity. In the other direction any monomorphism into $I(X)$ comes,
up to an isomorphism of its source, from a monomorphism into $X$. The
criterion that a monomorphism is invertible if and only if it is nonzero
therefore transfers from $X$ to $I(X)$.
