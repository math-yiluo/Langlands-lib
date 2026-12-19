# Proof of the unramified presentation

`unramifiedPicard` proves
[`UnramifiedPicardStatement`](UnramifiedPicard.md), a step in the
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.4 and Proposition 8.2.5 (printed pp. 143–144).

Choose a geometric Frobenius lift. Write $\sigma$ for its action on
completed points and $\varphi$ for the class map. By
`completedPicard_periodic`, the class of a representative $a$ has some
positive period $n$. Thus $k=a^{-1}\sigma^n(a)$ belongs to the integral
subgroup. By `completedLang` we can find an integral $d$ satisfying
$k\sigma^n(d)=d$. Now $ad$ has the same class as $a$ and is fixed by
$\sigma^n$. Transport through the coefficient point equivalence and apply
`completedPoints` to get a point over the unramified field mapping to
$ad$. The embedding in this descent agrees pointwise with the specified
embedding into the completion.

For the kernel, the norm of an unramified scalar is unchanged by the
completion embedding. Hence the inverse image of the valuation ring is
the ring of unramified integers. Apply this to every generic coordinate
of the original model using
`mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates` for
both coefficient fields and functoriality of evaluation.

Finally the extension of each Galois automorphism commutes with the
embedding. Composition of affine point maps carries this equality to
coefficient points, and `picardAut_class` gives it on classes.
