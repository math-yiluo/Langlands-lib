# Weighted local mass for every orbital character

`Langlands.Ngo.CompletedWeightedMassStatement` is an internal consequence of the completed Lie mass comparison, change of Galois field and the cup normalization of torus classes. It separates the construction of a weight from the geometric presentation needed for the local count.

Let $k$ be a nonarchimedean local field, fix a lift of geometric Frobenius and let $L$ be the completion of the maximal unramified extension. The induced automorphism preserves membership in the ring of integers in both directions. Take a reductive Lie orbit with torus stabilizer $J$ and smooth integral models of the group and stabilizer with connected special fibres. Write $P$ for the completed Picard group of the stabilizer model and $s$ for its Frobenius.

There is a multiplicative identification $C$ of the twist coinvariants of $P$ with the coinvariants of the cocharacter lattice computed over `SeparableClosure k`. For every $k$-isomorphism $e$ from the orbit's Galois field to this closure, there is a multiplicative equivalence $r$ on locally constant $H^1$ satisfying `CarriesOrbitCocycles`. This means that cocycles go to cocycles via $z'(e\sigma e^{-1})=J(e)z(\sigma)$. Every complex unit-valued character $\chi$ on the original $H^1$ has a fixed dual parameter $\xi$ satisfying `IsTransportedParameter`. In other words, evaluation on $r(z)$ by the local cup pairing with $\xi$ gives $\chi(z)$ for every class $z$.

Use a completed Lie test stable under the completed integral group whose restriction to rational sections is the original integral Lie test. Assume a Picard set with compatible Frobenius, a finite skeleton of its twisted groupoid, and a bijection with the resulting coset locus respecting Frobenius and the stabilizer action. The groupoid is finite in the sense of `GroupoidCardinality.IsFinite`. For every Haar measure $dt$ on $J(k)$, its stable count is the stable orbital integral times the volume of the integral stabilizer. For **every** compatible $\xi$ the weighted count is

$$
\operatorname{vol}_{dt}(\mathcal J(\mathcal O_k))\, O_\chi(d,dt),
\qquad
\omega(a)=\xi^{-1}\!\left(C([a])\right).
$$

Here the weight on twisted objects is `twistWeight` for the character $\omega$ on $P$. The parameter is inverted for geometric Frobenius. No uniqueness of the lift $\xi$, compatibility with a specified cameral chart, construction of the Lie test or realization of the Picard set by a Springer fibre is asserted.
