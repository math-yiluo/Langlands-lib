# Orbit invariants on completed transporters

Let $F$ be a nonarchimedean local field, $K$ its separable closure and $L$ the completed maximal unramified extension. Choose a lift of geometric Frobenius and let $\tau$ be the induced automorphism of $L$. Take a torus $T/F$ with a smooth geometrically connected integral model $M$. Write $P=T(L)/M(\mathcal O_L)$, with projection $\phi$ and induced Frobenius $s$.

`Langlands.Ngo.Counting.CompletedOrbitClassStatement` gives preservation of the integer ring by $\tau$ in both directions and a simultaneous choice of the completed point map on inertia invariants, the Frobenius comparison $e:H^1(F,T)\simeq (P_s)_{\rm tors}$, and an identification of $P_s$ with the Galois coinvariants of the cocharacter lattice. Here $P_s$ denotes the twist coinvariants. The identifications satisfy `IsTwistCharacterComparison`, so the inverse dual parameter on twists restricts to the cup character.

The additional assertion `AgreesOnTransporters` applies to any affine group $G$ of finite type over $F$ acting on a separated $F$-scheme $Z$, a rational section $x$, and a specified identification $T\simeq G_x$. For each $p\in G(K)$ with Galois-fixed translate of $x$, there is a locally constant $T(K)$-valued cocycle $z$ with image $p^{-1}\sigma(p)$ at every $\sigma\in\mathrm{Gal}(K/F)$. If $px=y$ and $gx=y$ for the same $y\in Z(F)$ and $g\in G(L)$, and $g^{-1}\tau(g)$ is the image of $a\in T(L)$, then
$$e([z])=[\phi(a)]\quad\text{in }P_s.$$
The formula holds for every such $g$, without a periodicity condition. The predicate allows a general commutative target $P$ with automorphism $s$ and a homomorphism $\phi:T(L)\to P$.

This is an internal compatibility of the transporter invariant of the rational orbit with the twist used to weight the local Picard quotient in Ngô §§1.7 and 8.2.4–5. The cocycle convention is for the left action.
