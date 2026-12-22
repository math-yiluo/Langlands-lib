# Image of one elliptic coordinate under twisted transfer

`SimpleCoordinateStatement` is a conditional form of the graded argument in Arthur, *The Endoscopic Classification of Representations*, §2.1, Corollary 2.1.2, (2.1.11), pp. 61–62. Arthur needs the transfer image to be the outer-invariant stable classes at a simple datum. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §3.1, Proposition 3.1.1(b), (3.1.9), p. 44, needs the entire stable quotient at each simple unitary embedding. Trivial action gives this special form of the fixed space.

The formulation uses the diagram and proper Levi filtration of `Langlands.Endoscopy.SimultaneousTransfer.Filtration`, based on Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(i) and I.4.12, pp. 95–97. All evaluations use the fixed Haar coordinates of that diagram. In particular the local matching rows include the transfer and index factors with those measures.

## Statement

Let $T$ be the top map from the source orbital quotient to the elliptic stable coordinates and $U$ its extension to proper pairs. Assume the source grading, lifting of fixed cuspidal families for each representative proper Levi, and the comparison of $T,U$ with constant terms and symmetries (`Layers.Comparison`). Also assume lifting of fixed stable cuspidal families at the top from the source cuspidal subspace.

Fix one elliptic coordinate $e$. The filtration `coordinateBelow L e n` on its stable quotient requires that relevant restrictions with Levi degree at least $n$ vanish. `SimpleRestrictions` imposes the following conditions on each class fixed by the automorphisms at $e$.

* All irrelevant restrictions vanish.
* Restrictions at two occurrences of the same proper pair agree in the identified stable quotient.
* For a class below $n+1$, each restriction of degree $n$ is cuspidal and fixed under **all** the automorphisms of that pair.

The conclusion is
$$
  \operatorname{im}(\operatorname{pr}_e\circ T)
   = \bigl(\mathrm{SI}(e)\bigr)^{\mathrm{Aut}(e)}.
$$
In particular, under the matching equations `Diagram.Transfers`, `OrbitalPair.Lifts` follows for any pair satisfying `Realizes`. The latter pulls regular indices back to the indices of the slice evaluations. Every source test's matching rows must be attainable as the transfer rows of a source slice, and every target slice must have the evaluations of a fixed stable class. These conditions do not ask for a source preimage of the target slice.

The simple-datum stabilizer calculation on Arthur p. 62 bears on the full invariance condition at a proper pair. Verifying these restrictions for a given datum, identifying the slice spaces, and proving the input transfer results are separate from this implication. The statement does not infer the restriction conditions merely from ellipticity.
