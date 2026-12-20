# The co-tempered scalar relation from local diagram and induction data

`CoTempered.ScalarReductionStatement` formulates a conditional reduction of the scalar relation in Theorem 1.10.5(2) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It combines the local packet calculation of §§4–5, Lemma 1.10.2, the reductions of §§6.2–6.3 and the marked diagram of §6.5. The conclusion is `R.Scalar (G.key ψ)` for the operators of the given `LocalSystem`. It concerns every presentation and every intertwiner from a marked summand. The distributional assertion is separate.

## Packet hypotheses

`L.PacketInput G` covers the two ranges in Hypothesis 1.10.4. Additional inputs are `L.TemperedInput G`, bijectivity of the tempered pairings through the degree of $G$, an assigned family of Aubert rows, and `DualInduction` for the row at the designated co-tempered parameter. The assignment identifies each packet with the dual labels and corrected old pairing. These data are used for multiplicity-freeness, separation by the pairing, and compatibility with induction.

## Inputs along a tower

Each realized splitting at the top must admit a normalized tower in the sense of `HasTower`. The predicate `DiagramStages` specifies its maximal stages. Each is co-tempered at the given group or a group of smaller degree, with the corresponding row of the same family. `HasStarTests` supplies a marked diagram, its path formula and the scalar equation for every inducing occurrence. The resulting reflection test is on one summand of each induction.

For the other summand, `PairedInductions` fixes the tempered parameter via that row's swap. It requires matching ranges on the two inductions, compatibility of the restricted inclusions with duality, and ordinary or componentwise operator comparison data. The original tempered splitting has two different marked indices, a realized occurrence correspondence and a finite group acting by the normalized operators. Independence of characters is required at the original tempered parameter. These hypotheses allow the distributional relation at the tempered parameter to be used for the scalar action via Lemma 1.10.2. The pair comparison and the one-summand test then furnish the reflection action throughout the splitting. The tower transfers this calculation to the general word.

The statement does not assert existence of the auxiliary data under Hypothesis 1.10.4 alone. In particular it leaves the specialized diagrams with their scalar equations, comparison models and normalized towers to be constructed.
