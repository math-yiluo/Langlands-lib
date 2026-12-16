# Deriving the two finiteness conclusions from compact support escape

`renardIwahoriHeckeEscape` first specializes `iwahoriHeckeDecomposition` at the same building, level, transversal and Haar measure. Chamber compatibility and `C0Plus_eq_inter_dominant` identify the dominant representatives in that theorem with $C_0^+F_0$. Since $1\in F_0$, monotonicity of the generated subalgebra yields $A\le M$.

The image of $C_0^+$ is a submonoid. The dominant inequalities are preserved by multiplication since the centralizer valuation is additive in additive notation. Part (3) of the decomposition gives multiplication of the mass indicators on this monoid. Consequently `HeckeAlgebra.Corner.finiteGenerationObstruction` applies with the given escape hypothesis. Its conclusion excludes even an ambient finite list whose left $A$-multiples span $M$ in the sense of containment in their complex span.

For the positive module conclusion, take the finite list of representatives supplied by part (5) of the decomposition and use their indicators. The products in the spanning assertion there use coefficients that belong to $A$ by construction. Extending from indicators to their complex span gives the asserted containment.

Finally, each of `iwahoriHeckeSubalgebraFiniteness` under the joint contraction and normalization condition, `renardIwahoriHeckeFullValuationImage` under equality of the valuation images, and the proposed unrestricted assertion would supply a forbidden finite list. This proves all three negations on the indicated hypotheses.
