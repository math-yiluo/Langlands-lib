# Interpolation data for an endoscopic induction

Let $E$ be an induction with actions $\rho,\sigma$, endoscopic Levi roots
$S$ and original Levi roots $M$. `endoscopic_closed` proves that $S$ is
reflection-closed and stable under $\rho$. Stability is `endoscopic_stable`.
For reflection closure, write $S$ as the roots in $M$ on whose coroots the
dual parameter is trivial. The linear reflection formula preserves vanishing
on the cocharacter defining $M$, and `coroot_reflect` preserves triviality of
the parameter. Thus `subDatum` and `subAction` give `endoscopicDatum` and
`endoscopicAction` on the original lattices. In `endoscopicChart` the
character map and root index map are identities. The two actions on
characters agree with Levi Weyl correction equal to one.

For a local unramified quotient $\pi$ over $F$, `DiagonalModel` collects
finite fields $k\subset K\subset L$, compatible constants in $F$ and its
separable closure, a diagonal twist over $K/k$ of exponent $r$, and regular
interpolation data for this chart with deck action induced by the twist.
The cardinality of $k$ is that of the residue field and $[L:K]$ is the
order of the Levi Weyl group. The model includes the bounds $1<r$ and
$r\,|D.I|<|k|$ used for interpolation.

`DiagonalModel.nonempty` assumes these bounds, prime characteristic $p$,
$r$ divisible by the quotient order, and both $r$ and the ambient Weyl order
prime to $p$. It uses `DiagonalTwist.exists_twist` and transfers the Weyl
unit hypothesis to the residue field. The size bound implies $|D.I|<|k|$,
so `RegularData.exists_extension` supplies the auxiliary extension, linear
generators and regular values. Finally `DiagonalModel.jet_nonempty` uses the
matching actions to prescribe the coefficients at any depth for any toral
representative of an integral local parameter.
