# Single-valuedness and transitivity for a fixed z-extension at infinity

`Arch.Weil.zRelativeFactor` proves the two laws in
[`ZRelativeFactorStatement`](ArchZExtension.md) for the same simultaneous
z-extension and absolute value throughout. The laws compare witnessed
values. In particular the definition requires a matching reference lift.
The prescription is that of Langlands and Shelstad, *On the definition of
transfer factors* (1987), §4.4, PDF p. 33, applied to the relative factor
of §3.7, p. 28. The two laws correspond to Theorem 3.7.A and Lemma 4.1.A.

## Identifying a matching lift

The proof adapts [the geometric image comparison](WeilZImage.md) to
archimedean choices. Given one such choice with strongly regular ambient
point, `conjugate_image` compares it to an admissible embedding at the
same endoscopic point. The endoscopic centralizer bound identifies the
two endoscopic tori over their group, preserving the point. Comparison
through the pinned tori gives a second identification under which the
maps agree in pinned coordinates, since they induce the same map on
cocharacters. The difference acts by a Weyl element. Using the coroot
correspondence, `weyl_image` realizes this action on the ambient side by
a normalizer element. Composing with the pinned comparison and evaluating
at the point gives a geometric conjugator of the two images.

In `unique_lift` one lift has the cover conjugator supplied by the
relative $\Delta_{III_1}$ witness. `regular_lift` gives strong regularity
upstairs, and the centralizer bound transfers it to the quasi-split image.
The preceding conjugator and the two image witnesses then make the lifts
geometrically conjugate via the twist. They project to the same strongly
regular point, so [`eq_of_conj`](WeilZRegular.md) identifies them.

## Prescribing the cochain and the lifts

For cochains $u,u'$ realizing one twist, `central_coordinate` locates
$d_\sigma=u'_\sigma u_\sigma^{-1}$ in each preimage torus. Its projection
commutes with the torus by the two twist equations. `change_cochain`
multiplies both cochain coordinates in the relative invariant by those of
$d_\sigma$. The quotient kills $(d_\sigma^{-1},d_\sigma)$ because the
first coordinate enters inversely and the difference is central. Thus the
same quotient cocycle and pairing witness work for $u'$. `dual_pullback`
and `independence_of_pullback` identify the selected values.

`at_lifts` uses both arguments to realize any matched value at prescribed
matching lifts with the cochain `z.inner₁.choose`. For uniqueness, use the
same lifts in both witnesses and apply
[`innerFormRelativeFactorIndependence`](ArchInnerIndependenceProof.md).
For the product, choose a first lift and take the next two from the
reference sides of $r_{12}$ and $r_{23}$. The three evaluations now have
the common points and cochain required by
[`innerFormRelativeFactorTransitivity`](ArchInnerTransitivityProof.md).
If the first pair has no matching lift, `zero_of_no_match` forces every
value with that first pair to vanish. This gives uniqueness and reduces
$r_{12}r_{23}=r_{13}$ to $0\cdot r_{23}=0$.
