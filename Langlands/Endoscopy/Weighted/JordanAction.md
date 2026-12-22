# Descent of the torsion action

The connected centralizer in Waldspurger's unramified descent is a
group over the ground field even when the endoscopic coordinate satisfies
a Galois equation twisted by central elements. This module gives the
construction used here for §5.4, pp. 151–152 of *À propos du lemme
fondamental pondéré tordu* and §5.4, p. 60 of the manuscript of 15 May
2006 of *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*.

Let $K/F$ be a Galois extension with $K$ algebraically closed, $G$ a
connected reductive group over $F$ and $e\in G(K)$. Assume that for each
$\sigma$ we have $\sigma(e)=z_\sigma e$ with $z_\sigma$ central in
$G(K)$. `DiagramJordan.innerAction` constructs an `InnerAction` consisting
of an automorphism over $F$ whose action on $G(K)$ is conjugation by $e$.

Use `baseChangeCoeffEquiv` to view $e$ as a rational point of $G_K$.
The Galois translates of this point induce the same inner automorphism
on rational points by centrality. The base change is smooth and hence
reduced, so `hom_ext_rationalPoints` gives equality of the morphisms.
The identity `radicalGaloisHom_comp_innerIso` applied to the identity
morphism identifies this equality with the canonical compatibility for
Galois descent. Use `Descent.GaloisHom.iso` and its base change formula
to descend the actual group isomorphism, then transport its action back
to coefficient points.

In characteristic zero the separable closure is algebraically closed.
For `DiagramJordan.exists_centralizer` use `rational_part` to obtain the
central discrepancy formula for the torsion part. The power relation
`aut_pow` and `primeToFixed` then give a neutral centralizer under the
explicit `WaldspurgerGroupBound` on the endoscopic group. This step
establishes existence without any quasi-splitness or integral model
assumption on that centralizer.
