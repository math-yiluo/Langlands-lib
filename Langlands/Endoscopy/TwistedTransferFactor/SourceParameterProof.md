# Proof of the dual source cycle comparison

`sourceParameter` proves [SourceParameterStatement](SourceParameter.md).

Projection to the quotient by the coroot image kills every cocharacter coming from the simply connected preimage. Evaluating a central character on these images therefore gives one. The Galois equivariance of projection and `algebraicFundamentalGroupComparison` at the inverse of the Weil projection show that pullback intertwines the contragredient actions. Evaluating at the projected and compared cocharacter also gives continuity. These three observations give the cycle $(ja,1)$.

Invert the compatibility equation in the commutative dual torus to obtain $j(a(w))s^{-1}w(s)$. The second component is $r(s)$, which proves the equality with $(ja,1)\partial s$ on representatives.

Finally `of_boundary` tests the two cycle equations after applying injective maps in both degrees. In the first equation the factors $w(s)$ and $w(s)^{-1}$ cancel. The second follows by equivariance of the differential. For the dual inclusion these maps are subtype inclusion and the identity. Regularity of the inverse cochain follows by continuity of inversion on complex units in each coordinate.
