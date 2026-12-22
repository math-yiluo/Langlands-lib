# Changing representatives before integral descent

In §5.1, p. 147 of *À propos du lemme fondamental pondéré tordu*,
Waldspurger allows a change of representative in the stable class to
make the centralizer of the prime-to-$p$ part quasi-split. Section 5.4,
pp. 151–152 then allows a further change for integrality. The constructions
here explain how to compose those changes at a regular endoscopic point.
They do not prove the existence of a quasi-split representative.

Write $\gamma=u\epsilon$. Suppose both $\gamma$ and $y\gamma y^{-1}$
satisfy the Galois equation for the same central cocycle.
`DiagramJordan.conjugate_fixed` cancels this cocycle and obtains
$y^{-1}\sigma(y)\in Z_H(\gamma)$ for every $\sigma$. The element $u$
belongs to that same group by commutation of the two factors. The full
centralizer is commutative, so the discrepancy commutes with $u$.
As $u$ is Galois fixed, so is $yuy^{-1}$.

`DiagramJordan.conjugate` transports the given decomposition by $y$.
Continuity of conjugation preserves compactness and the limit of the
$p$-power sequence, and the group automorphism preserves the equation
for the torsion exponent. The conjugate regular fibre gives the new
commutative centralizer.

If the transported decomposition admits an `IntegralRepresentative`
with conjugating element $v$, `DiagramJordan.combine` uses $vy$ on the
original decomposition. The torsion coordinate agrees with the given
integral one. `RegularDiagramFibre.locus_conj` identifies the original
rational matching locus directly with the final one, under the removal,
existence, geometric class, pinning and fixed direction hypotheses.
