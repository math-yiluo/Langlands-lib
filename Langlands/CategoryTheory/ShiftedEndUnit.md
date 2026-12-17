# Degree zero in the shifted endomorphism ring

Let $C$ be a preadditive category with additive integer shifts. Write
$E(X)$ for `Langlands.CategoryTheory.ShiftedEnd X`, the direct sum of
$\operatorname{Hom}(X,X[i])$ with multiplication given by shifted
composition. `ShiftedEnd.degreeZero` is a ring homomorphism
$\operatorname{End}(X)\to E(X)$. It places $s$ in the degree-zero
summand using the inverse of the shift-by-zero comparison.

`ShiftedEndUnitStatement` records three properties.

* For $x:X\to X[i]$, right multiplication by $s$ gives $x\circ s$.
  Left multiplication gives $s[i]\circ x$.
* Under an additive functor $F$ commuting with shifts and an isomorphism
  $e:F(X)\simeq Y$, the image of $s$ is the degree-zero class of
  $e\circ F(s)\circ e^{-1}$.
* Suppose $C$ is monoidal and $X$ is its unit. Assume that left tensoring
  by the unit commutes with shifts and that both the left unitor and the
  natural transformation $s\otimes -$ respect this comparison. Then
  $x\circ s=s[i]\circ x$ for every degree and $s$ acts centrally in $E(X)$.

The last assertion is motivated by the natural endomorphism of the identity
functor obtained by conjugating $s\otimes -$ by the left unitor. Its
component at the unit is $s$, and compatibility with shifts determines the
component at each shift of the unit.

This categorical lemma supports the coefficient action on cup products
in the projective freeness argument of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §§7.4–7.5, especially
p. 122, Proposition 7.5.1. Centrality here concerns the indicated degree-zero
classes only.
