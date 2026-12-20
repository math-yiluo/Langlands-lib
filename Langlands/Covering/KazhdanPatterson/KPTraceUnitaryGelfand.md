# Translated operator symmetry on products of complex general linear groups

`KPArchRadial.unitaryGelfand` proves `UnitaryGelfandStatement`. Let $G$ be a second countable locally compact Hausdorff group with a Borel Haar measure invariant under inversion. Choose a continuous group isomorphism with continuous inverse from $G$ to a product of copies of $\mathrm{GL}_r(\mathbb C)$. Suppose $f$ is bi-invariant under the preimage of the product of the unitary subgroups. If $T$ integrates $f$ vectorwise in a representation $\pi$ by bounded operators on a complex Banach space, with every integrand integrable, then $T\pi(g)T\pi(h)T$ is symmetric in $g,h$.

## Proof

For one matrix $g$ take the positive square root $H=(g^*g)^{1/2}$. The matrix $U=Hg^{-1}$ satisfies $U^*U=1$, hence is unitary. Since $UgU=H^2g^{-1}=g^*$, conjugate transpose preserves every unitary double coset. Apply this in all coordinates and transport the involutive anti-automorphism to $G$.

Composing the involution with inversion yields a continuous automorphism whose square is the identity. Its positive Haar scaling factor therefore squares to one and is one. Inversion also preserves the measure, so the anti-automorphism is measure preserving. Inversion invariance gives right invariance of the left Haar measure. Now `kpTraceGelfand` gives the symmetry.
