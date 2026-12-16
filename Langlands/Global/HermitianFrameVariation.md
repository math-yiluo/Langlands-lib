# First variations of frame isometries

For a finite dimensional normed real algebra with involution, consider a
family $f$ of isometries of the Hermitian triple parametrized by a normed
real vector space. `HasFrameVariation f D` says $f(0)=1$ and, for each
fixed triple $x$, the map $z\mapsto f(z)x$ has strict derivative at zero
sending $z$ to $D(z,x)$.

The operator derivative follows from these pointwise hypotheses by evaluating
on a finite real basis, taking the derivative of the tuple, then applying
the continuous linear reconstruction map. Uniqueness of derivatives of
evaluations identifies its value on every triple. This is the content of
`HasFrameVariation.operator`.

The product rule for applying a varying linear map to a varying argument
then gives `HasFrameVariation.mul`. At the identity the first variations
add, even when the isometries do not commute. `comp` handles continuous
linear changes of parameter, and `translate` gives the evaluation derivative
after a fixed translation on the left. These rules give a way to compute
frame orbit derivatives by multiplying elementary families.

`continuousAt` passes from operator continuity at zero to the topology of
`HermitianUnitaryTopology`. It uses the embedding into invertible
endomorphisms, whose projection to the endomorphism algebra is an open
embedding because the finite dimensional algebra is complete.
