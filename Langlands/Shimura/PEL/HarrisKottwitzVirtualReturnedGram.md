# The determinant identity for the returned period pairing

Let $M$ be a CM field embedded by $i$ in the algebra with involution, compatibly with complex conjugation. Write $\beta$ for the average of the rational pairing $\psi$ using the trace basis $H$. The rational number `periodDet` is the determinant of $\beta$ in the basis $b$ of $M$.

Suppose that the row $\beta(1,c(xa_0))$ is the Hodge pairing on $t,t i(x)$, with $c\ne 0$. Take a scalar extension $j$ of $i$ over $J$ and a factor $u$ such that $u u^*=j(z)$. Suppose the pairing on the frame at $x(1\otimes ac),y$ is $d$ times the extended Hodge pairing on $(1\otimes t)j(x)u,(1\otimes t)j(y)u$. If $L$ evaluates the frame in the bases $b,v$ and $O$ represents the pairing operator in the dual of $v$, `returnedGram_det` gives
$$
 N_{M/\mathbf Q}(a)\det(L)^2\det(O)=
 d^{|I|}\operatorname{periodDet}(b,\psi,H) N_{J\otimes M/J}(z)N_{M/\mathbf Q}(a_0)
$$
after mapping scalars into the common coefficient field.

This is a specialization of `periodGram_det`. The proof identifies the rational scalar structure on the CM field by uniqueness. It uses `cm_period_row` to recover the entire bilinear form from its row and `periodGram_returned` to move the product $u u^*$ to the second argument before taking determinants.
