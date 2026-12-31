# Changes of representatives in the archimedean relative factor

`Arch.Weil.Inner.independence_of_pullback` reduces the comparison of two
[inner-form choices](ArchFactors.md) for the same pairs and twist to a
pullback identity on dual tori. The calculation is the cancellation of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§§3.4 and 3.7. It uses the geometry of [WeilInnerTransport](WeilInnerTransport.md)
and [WeilInnerQuotient](WeilInnerQuotient.md) with
[archimedean sign evaluation](ArchDualityProof.md).

Write $Q$ for the product omitting $\Delta_{III_1}$. On one side of the
relative factor let $h,d$ take the twisted group point to the old and new
torus images. For $k=dh^{-1}$, `one_side` constructs an isomorphism of the
preimage tori inducing conjugation by $k$ and the ordinary cocycle
$A(\sigma)=k\sigma(k)^{-1}$ in the new preimage torus. Let $w$ be its
sign value. At the old image the old choice gives $\Delta_{III_1}=1$ by
[image normalization](ArchChoicePoint.md), while the new choice gives
$w^{-1}$. Thus `quasiSplitPart_transport` obtains $Q_{\rm new}=Q_{\rm old}w$
by [independence of the full product](ArchIndependenceReduction.md).

For the other side write $A',w'$ for the corresponding cocycle and value.
The two torus isomorphisms induce a map $m\colon U\to V$ on the quotient
tori. For two cochains inducing the same twist, `cochain_difference`
shows $u'(\sigma)u(\sigma)^{-1}$ is central. Its two contributions to the
relative cocycle lie together in the kernel of the new quotient map.
Writing $p,p'$ for the two maps to $V$, `relative_point` therefore gives
$$
 z_{\rm new}=m(z_{\rm old})\,p'(A')\,p(A)^{-1}.
$$
Under the dual pullback hypothesis, `hasSignValue_lcClass_of_eq_mul_mul_inv`
uses naturality and multiplicativity on cohomology to give the multiplier
$w'w^{-1}$ for the relative pairing. This cancels the multiplier $w/w'$
of the four-term ratio. Only the correcting units need to be inverted in
this cancellation.
