# The trace after determinant-one restriction

`dihedralRestriction` proves `DihedralRestrictionStatement`. It
computes the multiplicities of Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 774–775, Proposition 6.7,
in the split type (a) normalization of index one under the lift and
test hypotheses of `DihedralRestriction`.

Write $j$ for restriction, $R_g\phi(y)=\phi(yg)$ and $i$ for the
determinant-one embedding. For a tuple $b$ use its matrix $g$,
conjugation $a$ and product test $u$. The relation
$i(x)g=g\,i(a(x))$ gives

$$
\begin{aligned}
 \int u(x)(R_g\phi)(y\,i(x))\,dx
 &=\int p(a(x))\phi(yg\,i(a(x)))\,dx\\
 &=\ell(\phi)\Phi(yg).
\end{aligned}
$$

The second equality uses preservation of Haar measure and the given
projector on the lift. Thus `conjugate` gives
$D(u)j(R_g\phi)=\ell(\phi)j(R_g\Phi)$ for the discrete operator.
In particular $v=j(R_g\Phi)$ is fixed. Every restricted function can
be written as $j(R_g\phi)$ by translating back by $g^{-1}$.
`lineTrace` uses density and closedness of the span of $v$ to show
that the entire image lies in that span. By
`operatorTrace_eq_trace_of_range` the trace equals the trace of the
identity there, hence one if $v\ne 0$ and zero otherwise.

`restrict_ne` shows $v\ne0$ precisely for $\epsilon_b=1$. Indeed a
nonzero restriction gives $x$ with $\Phi(i(x)g)\ne0$, which forces
$\chi(\det g)=1$. Conversely, in the positive case choose a rational
matrix $q$ of determinant $\det g$. Then $qg^{-1}=i(x)$ for some $x$,
and $\Phi(i(x)g)=\Phi(q)=\Phi(1)\ne0$ by rational invariance.

Finally `HeckeDiscrete.fibreTrace` writes the trace as the sum of
single-copy characters weighted by multiplicity dimensions. The
product trace condition makes the character of a part equal to one
when its label is $b$ and zero otherwise. `Counts` gives the finite
set of these parts and identifies its sum with $m_b$. Uniqueness of
the sum now identifies $m_b$ with the trace just calculated.
