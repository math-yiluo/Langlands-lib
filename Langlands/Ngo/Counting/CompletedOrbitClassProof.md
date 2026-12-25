# Comparing a completed transporter with the Galois invariant

`Langlands.Ngo.Counting.completedOrbitClass` proves `CompletedOrbitClassStatement`. The comparison is used to match the character of a rational orbit in Ngô §1.7 with the local Picard weight of §§8.2.4–5.

## Stabilizer coordinates

Write $K$ for a separable closure of $F$, $I$ for inertia, $L$ for the completed maximal unramified extension and $\tau$ for geometric Frobenius on $L$. Given a rational section $x$ with torus stabilizer, let $E$ and $c$ be the identifications of the torus with the stabilizer on $K$-points and $L$-points respectively. For a transporter $p$ on $K$ with Galois-fixed endpoint, form
$$z(\delta)=E^{-1}(p^{-1}\delta(p)).$$
Equivariance of $E$ allows the cocycle to be transported through its inverse. Local constancy follows from local constancy of conjugation of $p$ and injectivity of the stabilizer inclusion.

`transfer` applies `transporterClass` with the projection $\phi\circ c^{-1}$, where $\phi$ is the Picard quotient on $T(L)$. The two required identities follow from equivariance of $c$ and $\phi$, and agreement of the maps on inertia invariants in the coordinates $E$ and $c$. For each $g$ with the corresponding endpoint and $g^{-1}\tau(g)=c(a)$ this yields $e([z])=[\phi(a)]$ in the twist coinvariants. The comparison uses the same $z$ for all $g$.

## Realizing the maps

`agrees` uses `completedPointDescent` for the ambient group and `completedSections` for the Galois-fixed endpoints. Each endpoint descends to a rational section, so `completedAction` gives both action and stabilizer compatibility. Changing from rational points of a base change to coefficient points commutes with the field action. The construction requires no Galois action on all completed points by a profinite group with discrete coefficients.

Finally `completedTorusComparison` gives triviality of the inertia cohomology in use here. Apply the comparison to the same point map and twist isomorphism supplied by `completedTorusWeights`. The identity `picardAut_class` gives equivariance of the Picard projection, so the inverse dual parameter convention is preserved.
