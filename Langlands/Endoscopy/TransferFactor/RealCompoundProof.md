# Cancelling the two real torus characters

`Langlands.Endoscopy.TransferFactor.realCompoundComparison` proves
`RealCompoundComparisonStatement`. The two conventions being compared are
Langlands–Shelstad, *On the definition of transfer factors* (1987), §3.5
(PDF pp. 27–28), and Kaletha–Mezo, §6.10, Lemma 6.10.6 (pp. 79–80).
The [statement](RealCompound.md) specifies the parameter compatibility and
the pairing normalizations used in the comparison.

Write $n_i=b(\mathrm{some}\ i)$ and let $A$ be the pullback by $\pi$ of
the character of weight $n$. The section on the last plane is trivial
because $b(\mathrm{none})=0$. The lemma `EllipticWeil.normal_section`
therefore identifies its torus parameter with the angular cocycle of
weight $n$. Equivariance of $J$ carries the cocycle law to the dual
torus of the lifts. The angular cocycle factors into the product of the
cocycles supported on one circle each. The pairing preserves this finite
product by induction, including the empty product since the image of the
identity is idempotent in a group. The single-circle hypotheses now give
$\langle\phi_G,y\rangle=A(y)$, using the identification of $Y$ with
the rational points in the pairing.

Take any witness for the ordinary value $v$, with cocycle candidate $c$
and matrices $c_G,c_H$. Substituting $c_H=j(c)c_G$ into the matching
equation, cancelling $c_G$ and using injectivity of $j$ give
$$
\phi_G=\phi_H\,\partial t\,c,\qquad
\partial t(w)=(w\cdot t)t^{-1}.
$$
The proof checks the cocycle law for this coboundary and for products
and quotients. Consequently $c$ is a cocycle and the pairing kills
$\partial t$. At the lift $y$ corresponding to the ordinary point this
gives $\tau(y)v=A(y)$. The selected value has a witness by the existence
hypothesis. Cancelling $\tau(y)$ shows that every witness gives the
selected value.

Finally `coordinates_of_lift` gives the unique geometric sign $z$ and
the angle $\pi(y)$. The compound splitting and `normalized_iff` express
the real factor as $\tau(y)(\operatorname{signLabel}(r,z)A(y))^{-1}$.
Multiplying by $v$ cancels the angular and connected terms. The sign is
its own inverse and the label is symmetric. For a signed Weyl lift,
`ComplexChart.class_lift` and uniqueness of the represented cycle give
the same class with sign $w^*t/s$. Injectivity of the coordinate map
identifies this with $z$.
