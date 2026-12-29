# The connected centralizer on the endoscopic side

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–5.3, pp. 147–151, the endoscopic torsion factor $\epsilon$ determines $M'_\epsilon$, and the logarithm $Y$ belongs to its Lie algebra. `DiagramFrame.Endoscopic` realizes this group with the maximal torus of a rational joining diagram. The construction allows the torus to be ramified.

## The group and its split component

`exists_adjoint` descends conjugation by a geometric coordinate whose Galois transforms differ from it by the central cocycle. On points this cocycle acts trivially by conjugation. Equivariance gives a homomorphism over the ground field, and faithful flat descent detects that it is an isomorphism.

`Logarithm.exists_endoscopic` removes the unipotent factor in the same diagram and applies this descent to $\epsilon$. The order of its adjoint action divides the given prime-to-residue-characteristic period. Under the endoscopic group bound, `primeToFixed` gives a closed connected reductive fixed group $E$. The embedding of the torus $U$ factors through $E$ because $\epsilon$ lies on $U$. It is still maximal there. Since a maximal torus is self-centralizing, the split component of $E$ lies in $U$. Factoring its inclusion gives `z` and the proof `component` for the composite inclusion in $E$.

## The Lie vector

`parameter` is the image of the original torus logarithm in $\operatorname{Lie}(E)(F)$. Its image in the ambient Lie algebra is the same as for the original inclusion of $U$.

`regular` shows that $U$ represents the full element centralizer in $E$. The torus centralizes its own Lie algebra. For the reverse inclusion, take a geometric point of the stabilizer and map it into the ambient group. Equivariance of the exponential and the defining equation for the logarithm show that it centralizes the unipotent factor. Membership in $E$ forces it to centralize $\epsilon$ as well. It therefore centralizes $\gamma$, whose commutative centralizer is precisely the torus on geometric points. Smoothness in characteristic zero upgrades this containment to a containment of subgroup functors.
