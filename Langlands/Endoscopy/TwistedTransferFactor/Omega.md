# The twisting character of a matrix datum

`OmegaStatement` recovers the continuous central cocycle specified by a matrix endoscopic datum, both in matrix coordinates and in the dual of the algebraic fundamental group. Given a compatible realization of the dual centre and a torus correspondence, this parameter gives a unique twisting character in each convention. The representative occurring in the conjugation formula gives the same character. The two conventions are inverse, and the identity parameter gives the trivial character.

## Coordinates and representatives

Use the [matrix datum](Datum.md) $D$ with specified parameter $a$ and conjugation cocycle $a'=D.\mathrm{cocycle}$. `CentralPairing.CentreChart` is a closed embedding $j$ of $\operatorname{Hom}(\pi_1 G,\mathbf C^\times)$, with its topology of pointwise convergence, onto the matrix centre $Z(\widehat G)$. The embedding intertwines the action through the specified Galois homomorphism with conjugation by every lift in the L-group. `Represents e a b` means $j(b(w))=a(w)$ for all $w$.

The datum explicitly imposes the continuous cocycle condition on $a'$ and relates $a$ to $a'$ by a central coboundary. The conclusion for $a$ uses that relation and the splitting of the endoscopic extension. Uniqueness of the lifted parameter is relative to the given chart.

## Characters

For the given torus correspondence interpreted classically, [Pairs](ReductivePairing.md) is the classical character relation. `Convention.normalize` acts on characters by the identity for `prime` and inversion for `renormalized`. `Corresponds` requires the normalized character to satisfy `Pairs`, and `Omega` applies this rule to a representative in the chart. Since both operations are involutions, this says

$$ \omega_{\Delta'}(g)=\langle g,a\rangle,\qquad
   \omega_{\Delta_D}(g)=\langle g,a\rangle^{-1}. $$

The assertion of continuity concerns the cocycles. The characters here are homomorphisms of abstract groups of rational points. The twisting automorphism enters the datum through the twisted dual element and is separate from the central parameter.

The correspondence hypothesis is [the torus version](../TransferFactor/ToralRelativeStatements.md), which requires `IsTorus` for each group scheme in the pairing, naturality and orbit laws.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 pp. 17–18, the character attached to the central class and the cohomologous representative in (2.1.4a).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 and §§5.3–5.4 p. 14, inversion of the pairing and the assignments of the twisting character. The chart comparison is a derived statement in the matrix model.
