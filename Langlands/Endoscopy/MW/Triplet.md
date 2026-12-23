# Triplets with rational origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.1–5, especially pp. 7–9, uses $(G,\widetilde G,\mathbf a)$.
`Triplet d ρ` fixes the group through the pinning data `d` and records its
connected reductivity. For a connected reductive group `geometricPinning`
provides such data. A choice of rational origin identifies $\widetilde G$
with $G$ by $g\mapsto g\delta$. In these coordinates the left action is
multiplication, the right action is multiplication through $\theta$ and
$1$ is a rational point. `Triplet.space` uses `rationalTwist`.
The order condition concerns the induced pinned automorphism, with the
full central torus retained.

The action `weilCentreAction` uses the star action and the continuous
homomorphism $\rho$ to the absolute Galois group. The class `a` lies in
`WeilClass d ρ`, the continuous first cohomology of this action on
$Z(\widehat G)$. `NonarchTriplet` uses the local Weil projection on the
algebraic closure. `RealTriplet` uses the projection of the real Weil
group transported from $\mathbb C$ by an isomorphism of algebraic closures.
`ComplexTriplet` uses $\mathbb C^\times$ and trivial projection.

`TripletStatement` gives existence in these coordinates for every class and
every twist of finite geometric outer order, including the ordinary group
with trivial class. Keeping the class fixed, the change of origin at $b$
uses $\operatorname{Int}(b)\theta$ and leaves both the pinned and dual
automorphisms unchanged. For any character $\omega$ the obstruction of
I.1.5 is independent of origin. When $\omega$ is nontrivial on the rational
fixed center, equivariant functions vanish. No triviality hypothesis enters
the definition. The construction of the character from the class in I.1.13
is outside this statement.

A representative $a$ supplies the multiplier in the defining equation of an
endoscopic datum. On $\widehat G\rtimes W$ it gives the automorphism
$(g,w)\mapsto(a(w)g,w)$ fixing the dual group pointwise. The last clause
identifies equality of cohomology classes with the second automorphism being
the first followed by conjugation by an element of $Z(\widehat G)$.
