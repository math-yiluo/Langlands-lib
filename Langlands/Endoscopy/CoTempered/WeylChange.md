# A Weyl change of parabolic on the compact picture

For the arrows of AGIKMS, Theorem 6.5.1, Steps 1 and 2, the standard
integral between parabolics with the same Levi must be followed by left
translation. `Series.WeylChange` implements this passage with the Weyl
normalization convention of §A.6. It takes a lift $w$ from the source to
the target, compact picture data for the pullback of the target parabolic,
and a Levi equivalence from each translated twist to the target twist with
underlying linear map independent of the parameter.

`back` uses the pullback parabolic with the original source twists.
`move` applies the translation $f(g)\mapsto f(\widetilde w^{-1}g)$ and the
induced Levi equivalence. Here is the compact calculation internal to this
construction. Write $\widetilde w^{-1}=ut$ by Iwasawa decomposition for the
pullback, where $t\in K$, and let $m$ be the Levi projection of $u$. For
$x\in K$ the translated section at $x$ is computed by normalized covariance
at $u(tx)$. The half modulus and the untwisted action at $m$ are the same
as at the origin. The ratio of the two twisting factors is
$\chi_p(m)/\chi_0(m)$, regular as a function of the source character.
`move_picture` therefore gives the compact map as this ratio times the
fixed map `atOrigin`. This works for representatives outside $K$ as well.
`rational` postcomposes a same-Levi polynomial numerator with that fixed map
and multiplies by the ratio. The denominator stays unchanged.

`compact` takes the Plancherel compact operator of a family of actual
`StandardIntegral` maps on an initial character set. `compact_apply` checks
its relation with the same-Levi operator on normalized sections by cancelling
the source compact equivalence. Given entire source twists, rational
continuation data for this family and an initial neighborhood in mixed
parameters, `initial` constructs the local law of `UpperContinuation`.
`normalized` applies a regular-function ratio $a/d$ on this family before
moving it. `normalized_apply` identifies the resulting operator on every
initial parameter with $a/d$ times the Weyl integral followed by the Levi
identification. The denominator $d$ must be nonzero on that set. Neither the
existence of the initial family nor its rationality is asserted here.
