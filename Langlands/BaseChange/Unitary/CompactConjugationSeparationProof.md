# Proof of separation by class functions

`compactConjugationSeparation` proves `CompactConjugationSeparation`. Write $A$ for the average over the maps $x\mapsto j(k)^{-1}xj(k)$. For a compactly supported continuous function $h$, the parametric integral is continuous. All translates have support in the compact image of $K\times\operatorname{tsupport}(h)$ by $(k,x)\mapsto j(k)xj(k)^{-1}$. This also controls the joint support in $G\times K$ and justifies Fubini. Thus $A$ preserves integration against each measure in the conclusion, including the two-sided Haar measure $\mu$.

Every conjugation of a given point can be realized by some $j(a)$. Left translation of $k$ by $a$ shows that $Ah$ is constant along conjugacy classes. Take $h=f-g$ and $q=\overline{Ah}$. Then $A(hq)=(Ah)q$ and the hypothesis yields
$$
\int_G |Ah|^2\,d\mu=\int_G hq\,d\mu=0.
$$
The proof converts the complex integral to the real integral of the squared norm. Positivity on open sets and continuity turn almost everywhere vanishing into pointwise vanishing. Linearity gives $Af=Ag$, and integrating the two averages gives the invariant measure assertion.
