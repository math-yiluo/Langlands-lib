# Integration over finitely many parahoric positions

`PositionIntegralStatement` gives the measure calculation in Waldspurger, *Endoscopie et changement de caractéristique – intégrales orbitales pondérées*, §6.9, pp. 1805–06, from the sum of the $J_{v'}$ to the iterated integral preceding (13). It separates the change of measure from the Lie discriminant, the identification of the positions, the descent of the test and the expansion of the weight.

Let $j:H\to G$ be a continuous homomorphism which is a closed embedding of second-countable locally compact Hausdorff groups. Use Borel spaces throughout, left Haar measures $dg,dh$ and assume that $dg$ is also right invariant. For a closed subgroup $T\subset H$ put $S=j(T)$. Equip $S,T$ with two-sided Haar measures whose pushforwards to $G$ coincide. Write $dS,dT$ for the compatible quotient measures on $S\backslash G,T\backslash H$, respectively, in the convention of `QuotientIntegration.IsCompatible` (in particular they are right invariant).

Let $K$ be compact open in $G$. For $n\in G$ define the following objects.

* `positionPiece` is $j(H)nK$.
* `positionMass` is $m_n=dh(j^{-1}(nKn^{-1}))$ in real numbers, with $j^{-1}$ denoting preimage.
* `positionMap` sends $(Th,k)$ to $S j(h)n k$, using the inclusion $j(T)\subset S$ to descend in $h$.

For a finite family $n_i$ with pairwise disjoint pieces, let $\Phi$ be a measurable complex function integrable on $S\backslash G$ and vanishing outside the images of the pieces. Then each $m_{n_i}$ is positive, each pullback is integrable for $dT\otimes dg|_K$, and
\[
 \int_{S\backslash G}\Phi\,dS
 =\sum_i m_{n_i}^{-1}\int_K\int_{T\backslash H}
     \Phi(S j(h)n_i k)\,dT(Th)\,dg(k).
\]
In particular, the weight in the orbital integrand can vary with $k$.

The formula is derived by restricting to each piece and translating on the right by $n_i$ in the argument of its integrand. The resulting support is in $j(H)(n_i K n_i^{-1})$. The compact open descent calculation of `QuotientCompactOpenDescent` divides by the Haar mass of the preimage in $H$, which is compact open since $j$ is a closed embedding. Conjugation preserves $dg$, so the compact integration returns to $K$. Product integrability is included to justify the indicated order of integration. In the application $H$ is the leading centralizer, $T$ the stabilizer there, and $j^{-1}(n_i K n_i^{-1})$ is to be identified geometrically with the parahoric at the corresponding position in $H$.
