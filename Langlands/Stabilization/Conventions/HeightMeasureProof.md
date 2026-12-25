# Change of Haar measures on the zero fibre

`Langlands.Stabilization.Conventions.heightMeasure` proves
`HeightMeasureStatement` from `Langlands.Stabilization.Conventions.HeightMeasure`.
See `HeightMeasure.md` for the conventions and sources. As there, $dg_0$ is
`Measure.haar` on $H=G(\mathbb A)$, $dx_0$ is inner product volume on $A$,
$ds_0$ is the measure of the given `Slice B`, $z$ is `Datum.lift` and $h$ is
`Datum.height`.

1. Uniqueness of Haar measure on $H$ and of additive Haar measure on $A$
   (`Measure.isMulLeftInvariant_eq_smul`, `Measure.isAddLeftInvariant_eq_smul`)
   writes the given measures as $dg=a\,dg_0$ and $dx=b\,dx_0$, and both
   scalar factors are positive. Pushing $dx=b\,dx_0$ forward along the
   continuous lift $z$ gives $z_*dx=b\,z_*dx_0$.
2. By `Slice.zero`, the measure $m=(a/b)\,ds_0$ is concentrated on the zero
   fibre $h=0$. Its product with $dx$ is $a\,(ds_0\otimes dx_0)$. Hence the map
   $J(g,x)=g\,z(x)$ sends $m\otimes dx$ to $a\,dg_0=dg$, by `Slice.product`.
3. For any s-finite measure $\sigma$ on $H$, pushing $\sigma\otimes dx$ along
   $J$ is the same as pushing $\sigma\otimes z_*dx$ along multiplication. This
   follows by writing $\sigma\otimes z_*dx$ as the image of $\sigma\otimes dx$
   under the product of the identity and $z$, and composing maps.
4. The map $C(g)=(g\,z(h(g))^{-1},h(g))$ is measurable, by continuity of the
   character logarithm, the projection and the lift. Suppose $\sigma$ is
   concentrated on the zero fibre. Then the first coordinate of almost every
   pair for $\sigma\otimes dx$ has height zero, so by `Datum.height_mul_lift`
   the composite $C\circ J$ is the identity almost everywhere. If moreover
   $J_*(\sigma\otimes dx)=dg$, composing gives $C_*dg=\sigma\otimes dx$.
5. Applied to $m$, step 4 gives the asserted formula
   $C_*dg=((a/b)\,ds_0)\otimes dx$.
6. For the characterization, let $\sigma$ be s-finite, concentrated on the
   zero fibre and with multiplication sending $\sigma\otimes z_*dx$ to $dg$.
   By step 3 and step 4, $\sigma\otimes dx=C_*dg=m\otimes dx$. Evaluating both
   products on $E\times\overline B(0,1)$ for measurable $E$ and cancelling the
   finite positive $dx$-mass of the closed unit ball gives $\sigma(E)=m(E)$,
   so $\sigma=m$. Conversely, $m$ has both properties by steps 2 and 3.
