# Descent of the orbit and its conjugation maps

`completedOrbitDescent` proves `CompletedOrbitDescentStatement` by applying `completedSections` first to the underlying scheme of the group and then to the scheme it acts on.

For the group, fixed sections are precisely the fixed subgroups in the two coordinate systems. Each pair matched by the section equivalence comes from a common rational point. To prove multiplicativity, descend the two factors to $h,d\in G(F)$ and use that precomposition of sections commutes with multiplication. The product on each side extends $hd$.

For the action, naturality for the automorphism of the completed test gives the Frobenius identity. Descend the acting element and the input section. Naturality for both projections shows that their translates come from the same rational section. Injectivity of the section equivalence gives reflection as well as preservation of equality. For the geometric orbit, descend the target and apply the existence equivalence in `completedOrbit`.

For conjugation, take the rational target underlying the translate by $p$. The hypothesis on $g$ identifies its target with the extension of that same section. Descend $E^{-1}(a)$ and $z$ to $h,d$. Equivariance and injectivity of section extension show that $h$ stabilizes $x$ over $F$. The second part of `completedOrbit` now transfers the conjugation equality for these two rational elements to the completed field.
