# The completed twisted skeleton and integral rational orbits

`Langlands.Ngo.CompletedIntegralOrbitsStatement` is an internal reduction for the local mass comparison of Ngô §8.2. It combines the integral orbit description of a twisted coset groupoid with descent from the completed maximal unramified extension. Its purpose is to express the finiteness condition in `OrdinarySingleCountStatement` over the original local field.

Let $k$ be a nonarchimedean local field, $L$ the completed maximal unramified extension and $\rho$ the automorphism induced by a lift of geometric Frobenius, with the indicated preservation and reflection of integrality. Use a `ReductiveLieOrbit` $d$ with affine locally finite type torus centralizer $J$ and an integral model $\mathcal J$ of $J$. Both the ambient model $\mathcal G$ of $d$ and $\mathcal J$ are smooth with connected special fibre. Take any `CosetFibre` on the completed cosets for these data, including its Picard action, Frobenius, compatibility laws and twist coordinates.

`d.integralOrbit` is the orbit of a rational Lie point under $\mathcal G(\mathcal O_k)$. The set `d.integralOrbits` consists of the orbits represented by points in the model Lie lattice whose extension to the separably closed field of $d$ belongs to the orbit of its distinguished point $x$.

There is an equivalence from the skeleton of the Frobenius twist groupoid to `d.integralOrbits`. Suppose a twisted object has Picard twist represented by $j\in J(L)$ and underlying coset represented by $g\in G(L)$, with $c(j)\rho(g)=g$ for the given embedding $c$ of the stabilizer. Its image contains a rational point extending to $g^{-1}\cdot x_L$. The equivalence concerns isomorphism classes. It neither computes their automorphism groups nor asserts finiteness.
