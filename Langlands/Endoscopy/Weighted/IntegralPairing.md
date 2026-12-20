# Testing the torus pairing at one Frobenius lift

In the cohomological normalization step of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 155, one needs an integral vanishing
argument on torus points. `IntegralPointModel` gives a smooth affine model
with connected special fibre for the degree-zero group of a torus complex.
It includes an equivariant identification of the geometric points of the
generic commutative group with the given degree-zero group. The model is
over the integers of a nonarchimedean local field $K$.

`inclusion` is the [map from unramified integral points](IntegralGeometric.md)
in these coordinates. Its image consists of inertia-fixed points having
integral coordinates. `frobenius` and `lang` supply the [integral Galois
action](IntegralGalois.md) and Lang surjectivity on the completion.

Suppose $z$ is a locally constant cocycle of the absolute Galois group,
trivial on inertia $I$. Choose an arithmetic Frobenius lift $\phi$.
`range_of_frobenius` only requires integral model coordinates for $z(\phi)$.
For $i\in I$ the two expansions of $z(i\phi)=z(\phi(\phi^{-1}i\phi))$
show $i(z(\phi))=z(\phi)$, so $z(\phi)$ belongs to the image of the
inclusion. The cocycle law and equivariance give the same conclusion on
the powers $\phi^n$ for $n\ge 0$, hence on $\phi^n I$. Local constancy and
density give it on the whole group.

`pairing_one` applies [unramified reciprocity for a torus](UnramifiedPairing.md)
to a pair of cycles. It assumes the degree-zero cocycle on the Galois side
satisfies the preceding test and the dual cocycle is trivial on the specified
Weil inertia. It also assumes the valuation kills the differential of the
integral subgroup and the degree-one component of the Galois cycle. Under
these hypotheses the pairing equals one.
