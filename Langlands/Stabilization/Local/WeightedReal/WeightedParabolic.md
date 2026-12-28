# Real parabolic substitution with weights

`WeightedParabolicStatement` retains the quotient variable in the radical change
of variables used in Arthur, *The local behaviour of weighted orbital integrals*,
pp. 250–252 and 255, especially (6.6). This version treats one real twisted
parabolic with the fixed Levi. It assumes the spanning condition on radical Lie
weights, compatibility for the Levi quotient, and the Levi-first Iwasawa formula
for the ambient Haar measure.

Write $O(q)=x^{-1}p\tau(x)$ for a representative $x$ of the Levi coset $q$.
For sufficiently small regular $H$, let $N(O(q),u)$ be the old unipotent
coordinate corresponding to the new coordinate $u$. This substitution is Borel
and a bijection on each fiber. The ambient quotient measure is the image of
$c(H)\,dq\,du\,dk$ by the map sending $((q,u),k)$ to the coset of
$j(x)i(N(O(q),u))k$. If $A$ and $B$ act on the Lie algebra of the radical by
the unperturbed twisted element and the origin respectively, then
$$
 |D^G(\exp(H)p)|^{1/2}c(H)\longrightarrow
 |D^M(p)|^{1/2}|\det A|^{1/2}|\det B|^{-1}.
$$
The group coordinates here use `LeviChart.point` for the ambient twisted element.

Every character of the ambient real group kills the radical. In both the larger
Levi integrands and the original corrected face integrands, the weight is taken
at $i(N(O(q),u))$. The test is evaluated at the induction point with Levi
coordinate $\exp(H)O(q)$ and radical variable $u$. The multiplier is the Levi
quotient character times the character of $k$, with value zero when the
character is nontrivial on the neutral Levi centralizer. These are pointwise
identities for arbitrary tests. Integrability and passage to the limit require
further estimates.
