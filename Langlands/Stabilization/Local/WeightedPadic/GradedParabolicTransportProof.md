# Transport of normalized constant terms on the orbital quotient

`transportConstantTerm` proves `TransportConstantTerm` by computing an ambient orbital integral in two systems of Iwasawa coordinates. The argument adapts the change of variables in `parabolicOrbit` to a translated copy of the first chart. Both computations use the neutral centralizer measures at the **second** chart's point.

Write $P,Q$ for the first and second charts, $w=E.f$ for the Levi group isomorphism, and $s(m)=w(m)E.a$. Write $b^x$ for right twisted conjugation by $x$. The two identities in `Transport` give
$$
x i_P(y)=i_Q(w(y))x,\qquad j_P(m)=j_Q(s(m))^x.
$$
Here $i$ is the group inclusion and $j$ is the twisted inclusion. `embeddingShift` proves the second identity from the change of origin. Applying it after Levi conjugation and using injectivity gives $s(m^y)=s(m)^{w(y)}$ in `conjugationShift`. At $m=1$ this gives the intertwining relation for the two adjoint actions on rational points. Density of those points in the smooth connected source Levi gives equality of the scheme maps. Thus `chartShift` supplies a `ChartIso`, so the two Levi square-root discriminants at $m$ and $s(m)$ agree.

Take a common regular point $v=s(m)$ for $Q$, using surjectivity to choose $m$. Ambient regularity transports along $x$. Semisimple descent and `regular_of_ambient` give regularity on the first Levi as well (`toralShift`). The commutator Jacobian $a$ and the positive normalizing factor $r=P.\mathrm{root}(m)$ therefore satisfy
$$
d_G(j_Q(v))=d_N(v)\,r a,
$$
where $d$ denotes the square-root discriminant. This follows from `leviDiscriminant`, `leviJacobian`, ambient conjugation invariance and the Levi comparison above.

## Integration in translated coordinates

Suppose $w_*dm=c\,dn$ for the actual Levi measures. In `translatedIwasawa`, left translation by $x$ preserves the ambient Haar measure. Translating the first Iwasawa formula and changing the Levi variable sends $c\,dn\,du\,dk$ to the ambient measure by
$$
(n,u,k)\longmapsto i_Q(n)xuk,
$$
with $u,k$ from $P$. The identification of the neutral centralizers $A,H$ at $v,j_Q(v)$ preserves their subgroup measures by the compatibility for $Q$. Hence `quotientMeasure_eq_smul_map_product` gives the same formula on left quotients by $A,H$.

If the character is nontrivial on $H$, its restriction along $i_Q$ is nontrivial on $A$, and both weighted integrals vanish by definition. Otherwise `translatedOrbit` uses the quotient formula and Fubini. Integrability follows from ambient convergence and $c\ne 0$. At a representative $n=w(y)$ the conjugation in the integrand is by $x i_P(y)uk$, so the argument becomes $j_P(m)^{i_P(y)uk}$. The character splits off $\omega(i_Q(n))\omega(x)$ and is trivial on the radical.

`integralFiber` changes the radical variable by the twisted commutator at $m^y$. Its pushforward contributes $a^{-1}$ and the normalizing factor is constant along this Levi orbit. After multiplying by $c$, the inner integral thus equals
$$
(ra)^{-1}\omega(i_Q(n))\,c\omega(x)\,P.\mathrm{constant}(\omega,f)(m^y)
=(ra)^{-1}\omega(i_Q(n))g(v^n).
$$
The discriminant relation cancels this denominator. This proves `shiftedEvaluation`, equating the normalized orbital integral of $g$ to the ambient one. `SourceRestriction.evaluation` gives the same value for the constant term through $Q$. Finally `leviSeparation` detects membership of their difference in the orbital kernel on these common regular points.
