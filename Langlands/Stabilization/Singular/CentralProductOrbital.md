# Orbital integrals at a product with a central coordinate

For topological groups $G,H$ with $G$ second countable, fix $x\in G$ and $y\in Z(H)$. Let $\nu$ be an s-finite Borel measure on $G_x\backslash G$. With `centralProductQuotient` as product quotient measure, `CentralProductOrbitalStatement` gives

$$O_{(x,y)}(f\otimes g)=O_x(f)\,g(y).$$

This formula uses the total Bochner integral on both sides. It does not assert convergence for arbitrary functions.

For the quotient normalization assume that both groups are locally compact, Hausdorff, second countable and equipped with Borel Haar measures. Give the two centralizers σ-finite Haar measures invariant also on the right. Assume the first orbital quotient measure satisfies the Weil formula and that the measure on $H_y$ pushes forward to the given measure on $H$. Then the transported product of the two centralizer measures is right invariant, and the indicated quotient measure satisfies `QuotientIntegration.IsCompatible` for this measure and the ambient product measure.

The motivating case is the orbital integral in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.3, pp. 391–393, for a product with the identity in the second factor. The assertion gives the measure calculation when the factor measures are chosen as above. It makes no independent claim about Tamagawa measures.
