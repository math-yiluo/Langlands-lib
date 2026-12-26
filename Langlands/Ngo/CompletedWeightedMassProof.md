# Proof of the completed weighted mass formula

`Langlands.Ngo.completedWeightedMass` proves `CompletedWeightedMassStatement` by combining the two completed comparisons with transport of cocycles.

The torus and the special fibre of its integral model are smooth connected group schemes over fields. Each has a section given by the identity, so each is geometrically connected. The generic and special fibre criterion over a discrete valuation ring gives geometric connectedness of the model morphism. This supplies the hypothesis for `Counting.completedOrbitClass` under the assumptions of `completedLieMass`.

Use `Counting.completedOrbitClass` over the canonical separable closure. It gives the torsion comparison $b$ and the full twist coordinates $C$ independently of the choice of field isomorphism. For a given isomorphism, `Counting.orbitClassChange` gives the cohomology map $r$ and proves transporter compatibility of $b\circ r$.

The character calculation works for any commutative group with the comparison `Counting.IsTwistCharacterComparison`. Write $d$ for the class map normalized by the local cup pairing. Evaluating the comparison of characters at $b(r(z))$ gives

$$
\xi^{-1}(C(b(r(z))))=\operatorname{torsionRestriction}(\xi)(d(r(z))).
$$

Applying the extension property to $\chi\circ r^{-1}$ produces a parameter with the required cup values. Conversely, for every parameter with those values, the displayed identity equates $\chi(z)$ with the inverse-parameter weight at every representative of the corresponding twist. This uses only equality in the twist quotient.

Finally `completedLieMass` gives finiteness and the stable count for the specified test and presentation. Insert $b\circ r$ and the character equality in its weighted formula. Invariance of the weight follows from `Counting.twistClass_apply`. Both counts retain the same Haar measure and the volume of the integral stabilizer.
