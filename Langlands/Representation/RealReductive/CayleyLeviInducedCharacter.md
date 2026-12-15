# Adjacent chamber characters from finite-index induction on the Cayley Levi

Let $M$ be the norm-one Levi at a Cayley wall, $H=M^\circ$, and
$U=H\langle C\rangle$ for the central coroot sign $C$.
`wallLeviExtensionSign` regards $C$ as an element of $U$ via its cyclic
subgroup. Suppose the Levi action $δ$ is isometrically intertwined with
finite-index induction of an action $π$ of $U$, and $π$ restricts to a Hilbert
representation $σ$ on $H$.

* `wallLeviComponentSum_eq_of_induced` applies
  `fullSliceCharacter_eq_intermediateSubgroupCharacterSum` to the regular
  character of $δ$ and a local regular trace density $θ$ of $σ$ with respect
  to `componentSliceMeasure`. The compact Cartan makes the split Lie component
  vanish. The section `compactNormalizerRep` gives the representatives used
  by `wallLeviComponentSum`.
* `wallLeviSign_action_of_induced` transfers the scalar action of $C$ from
  $π$ to $δ$. Every coordinate has the same scalar since each quotient
  representative fixes $C$ by conjugation.
* `inducedCharacter_eq_adjacent_of_induced` substitutes these two facts into
  `inducedCharacter_eq_adjacent_of_connected`. Under its rank-one wall,
  basic induction, adjacent limit and trace hypotheses, assume the scalar is
  `wallResidualSign` and $θ$ satisfies the connected compact Cartan formula
  for the restricted parameter and positive system. For all sufficiently
  small transverse displacements and every positive ray parameter, the
  ambient induced character equals the sum of the two adjacent densities.

The result assumes the intertwining isometry and the connected character
formula. It gives a local comparison on the split Cartan.
