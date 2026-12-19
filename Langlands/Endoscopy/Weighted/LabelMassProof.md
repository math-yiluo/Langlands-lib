# Change of representative for the graded mass

`labelMassInvariant` proves [`LabelMassStatement`](LabelMass.md).

**Conjugating a change of list.** For automorphisms $w,b$ of the character
lattice and a tame operator $\tau$,
$$
 \operatorname{changeLabel}(w b w^{-1},\tau_*,w l)
 =w\cdot\operatorname{changeLabel}(b,\tau_*,l),
$$
where $w\cdot$ is `weylLabel w`. Entry by entry, both sides send $(r,X)$
to $(r,\tau_r\circ X\circ b^{-1}\circ w^{-1})$. On the left this uses
$w^{-1}(wbw^{-1})^{-1}=b^{-1}w^{-1}$; on the right, post-composition with
the additive map $\tau_r$ commutes with precomposition by $w^{-1}$. The
Lean proof checks this by unfolding the list maps.

**Inertia matrices.** Let $a\in$ `labelInertia S l`, coming from $\tau$
with trivial first coordinate and $v$ in the Levi Weyl group with
$\operatorname{changeLabel}(v,\tau_*,l)=l$ and $a=v$. The conjugate
$b=wvw^{-1}$ stays in the Levi Weyl group, and by the identity above
$\operatorname{changeLabel}(b,\tau_*,wl)=wl$. So $b$ belongs to
`labelInertia S (weylLabel w l)` and $bw=wa$ as maps of the lattice.

**Fixed spaces.** Extending $bw=wa$ to $\mathbb Q$ shows: if $wx$ is fixed
by every map for $wl$, then $w(ax)=b(wx)=wx$ for every map $a$ for $l$, and
injectivity of $w$ gives $ax=x$. Hence $wx$ in the fixed space for $wl$
implies $x$ in the fixed space for $l$. Applying the same implication to
$w^{-1}$ and the list $wl$, and using `weylLabel_mul` and `weylLabel_one`,
gives the converse. So the rational extension of $w$ maps
`labelInertiaFixed S l` onto `labelInertiaFixed S (weylLabel w l)`.

**Mass.** The representative chosen in `labelOrbitMass` has the same orbit
as $l$, so by `labelOrbit_eq_iff` some $w$ in the Levi Weyl group carries
it to $l$. The previous step for this representative and $w$ gives a
linear isomorphism between the two fixed spaces, which therefore have the
same dimension. The two masses $(\# k)^{-d/2}$ coincide.
