# Integral conjugation over the base field

Let $G$ be an affine group scheme over the local field $F$ with integral
model $H$. Fix a finite Galois splitting field $E$ in the separable closure
$K$ as in [the ambient pinning](LieCompactCharacter.md). We use the integer
rings of the given valuations on $F$ and $E$.

`LieIntegralPinning` specifies a closed split torus in the base change of
$H$ to $\mathcal O_E$, indexed by a finite set $N$, and a Galois-equivariant
map from the geometric ambient torus $Q$ into $G(K)$. For a cocharacter
$m$ the image of its evaluation at $z\in E^\times$ must agree with the
point of the generic torus with coordinates $z^{c_n(m)}$, where
$c\colon M\to\mathbb Z^N$ is supplied. Only the map on evaluations and
the closed integral torus are needed for the integrality argument.

`integral` proves that each element of `fixedUnits` maps to the geometric
extension of a point in the integral subgroup of $G(F)$. Thus
`exists_conjugation` realizes the [nontrivial Lie multiplier](LieCompactCharacter.md)
by an actual integral rational element. Here the actions on the space of
the factor must agree whenever the two group elements have the indicated
common adjoint image. The hypotheses on the inertia action, stabilizer,
and pairing are those of the ambient pinning calculation.

## Proof

First map the integral points over $E$ into geometric points. The resulting
subgroup contains the images of all the generators used to define `fixedUnits`.
Indeed integer powers, including negative powers, of an integer unit are
integer units. Apply the [split torus criterion](../../GroupScheme/IntegralModel/SplitIntegralPoints.md)
to these coordinates and pass to the generated subgroup.

Next descend the geometric point by [Galois descent on affine coordinates](../../GroupScheme/AlgebraicGaloisPointDescent.md).
Its extension to $E$ coincides with the given integral representative
because extending coordinates from $F$ to $E$ and then to $K$ agrees with
direct extension, and extension from $E$ to $K$ is injective. The
[valued extension criterion](../../GroupScheme/IntegralModel/ValuedIntegralPointDescent.md)
then gives integrality over $F$. The action comparison transports the
adjoint character value to this rational element at every point of the
Lie factor.

This is the integral realization used for forward conjugation in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 155 (`waldspurger-2009-twisted-weighted-fl`). It applies to a supplied
hyperspecial model with these coordinates. It leaves the construction of
the compatible torus and lattice data for each diagram separate.
