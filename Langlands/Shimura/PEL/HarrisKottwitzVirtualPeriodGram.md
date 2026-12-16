# The averaged period pairing in returned coordinates

`VirtualForms.periodGram` extends a rational bilinear form $\beta$ on a field $M$ to $J\otimes_{\mathbf Q} M$. It accepts the rational algebra structure used in forming the tensor product. The uniqueness of this structure reduces evaluation on $1\otimes x,1\otimes y$ to the usual scalar extension formula.

Suppose $i:M\to A$ carries CM conjugation to the rational involution and $P$ is the Hodge form. For the trace average $\beta$ of a period form, `cm_period_row` turns a single row identity
$$
 \beta(1,c(xb)) = P(a,ai(x))
$$
into $\beta(x,y(cb))=P(ai(x),ai(y))$. This follows by moving $x$ across the average using conjugation, evaluating the row, then using the right adjoint law for $P$.

More generally suppose $\beta(x,ym)=P(ai(x),ai(y))$. Write $j$ for the extension of $i$ and $v(x)=(1\otimes a)j(x)$. If $j(z)=u u^*$, `periodGram_returned` gives
$$
 P_J(v(x)u,v(y)u) = \beta_J(x,y(z(1\otimes m))).
$$
Tensor induction first extends the rational equality. Moving the right factor $u$ across the Hodge pairing then produces $u u^*$ on the second input. This applies in particular to the inverse norm conjugator and the returned pairing factor.
