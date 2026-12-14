# Rank one transformations of Hermitian triples

`frameUnitary` is the group of base-linear automorphisms preserving the full pairing $H$ of `HermitianTracePhase`. The construction below is a direct calculation for the right module convention. It gives the one-vector case of extension of isometries needed to separate nonzero rational triples into orbits by their Hermitian values.

For $a$ symmetric and a unit $d$ with $d+\sigma(d)=H(u,u)$, the transformation
$$
T(x)=x-u d^{-1}H(u,x)
$$
satisfies $H(u,T(x))=-\sigma(d)d^{-1}H(u,x)$. This identity gives the inverse by replacing $d$ with $\sigma(d)$. Substituting it into the expansion of $H(T(x),T(y))$ proves preservation of the pairing. For $H(x,x)=H(y,y)$ one may take $u=x-y$ and $d=H(u,x)$ whenever this is a unit. The transformation then sends $x$ to $y$.

`exists_frameUnitary` assumes a rational algebra in which every nonzero element is a unit, and an invertible symmetric coefficient. At nonzero level, if the indicated parameter vanishes, replacing $y$ by $-y$ makes it twice the nonzero level. Compose with negation. At zero level, send both nonzero vectors to $(0,1,0)$. A nonzero last coordinate gives a unit parameter immediately. With zero last coordinate the middle coordinate must be nonzero, since the first summand is anisotropic. Pass through $(0,0,1)$ in this case. This proves transitivity for the full unitary group.
