# Changing the Galois field in the orbit comparison

`Langlands.Ngo.Counting.OrbitClassChangeStatement` states the functoriality needed to use the same comparison of orbit invariants with different models of a separable closure. It applies to any isomorphism $e:K\simeq_F K'$ and any commutative group scheme $T/F$.

There is a unique multiplicative equivalence $r$ from `TorusH1 F K T` to `TorusH1 F K' T` with the following two properties.

* For every locally constant cocycle $z$ there is a locally constant cocycle $z'$ representing $r([z])$ with $z'(e\sigma e^{-1})=T(e)(z(\sigma))$ for all $\sigma$.
* For every second field $L/F$ with automorphism $\tau$, abelian group $P$ with automorphism $s$, and coefficient homomorphism $\varphi:T(L)\to P$ in base-changed coordinates, if an equivalence $b$ over $K'$ with the torsion subgroup of the twist coinvariants satisfies `AgreesOnTransporters`, then $b\circ r$ satisfies it over $K$.

This is an internal compatibility statement derived from the cocycle presentation of locally constant cohomology and the action on sections. Only the field used to compute the Galois invariant changes. The second transporter, the Frobenius coboundary convention and the twist quotient stay fixed. No existence of a comparison $b$ or of an isomorphism of fields is asserted here.
