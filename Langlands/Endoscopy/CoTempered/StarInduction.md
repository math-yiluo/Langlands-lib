# Induction for the scalar equation

`StarInductionStatement` isolates the induction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§7.2–7.6, using Corollary 6.5.2. It is conditional on the case comparisons and their supporting representation theory. Its conclusion is the equation for every member of a family of good-parity data. Indexing the family allows different occurrences or choices of identifications for the same blocks.

The induction variable is the degree \(n\) of the inducing parameter. By `StarCaseData.degree` this is the sum of the products of block lengths and Weil dimensions. Almost supercuspidality of the inducing representation is tested using parabolics over the same field as the gamma factors. The initial case is §7.3. For the other members, `Derivatives` requires a derivative system with its criterion, a realization as in `FirstWitnessRealization`, and the corrected generator values on the blocks. These allow `StarChainStatement` to give the alternatives of Lemma 7.2.3.

In cases (a) and (b) the comparison reduces the equation to one of strictly smaller degree. The latter belongs to the family or has degree zero, Arthur length one, identical ambient and residual members, and matching component indices. The separate degree-zero implication covers this endpoint even in the absence of a parabolic presentation.

In case (c) the smaller instance may have mixed type. Here `MixedStep` requires the specialized maps, the commutative diagram of Theorem 6.5.1, the action on the selected summand, and the comparison back to the original equation. `StarScalarStatement` converts that action into the smaller equation. The mixed instance need not belong to the family.
