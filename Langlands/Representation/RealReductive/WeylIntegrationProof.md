# The Weyl integration formula on the zero group

`weylIntegrationStatement` proves `WeylIntegrationStatement` for linear real reductive groups with connected real points. The formula is that of Wallach, *Real Reductive Groups I* (1988), §2.4.4, printed p. 63, in the integrated form of §7.4.1, printed p. 243. It also corresponds to Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 5.27, printed pp. 137–141.

`cartanSubgroupStatement` gives full Haar measure to the regular locus. The proof passes this fact and the Cartan representatives to `weylIntegration_of_ae_isRegular`. That lemma uses the conjugation pushforward and Fubini to establish absolute convergence and compute the integral over each regular conjugacy image. These images are measurable and disjoint, and their union is the regular locus. Summing their integrals gives the formula.
