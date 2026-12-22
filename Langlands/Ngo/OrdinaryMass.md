# The ordinary comparison as an identity of local masses

`Langlands.Ngo.OrdinaryMassStatement` combines the normalizations in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§1.7 and 1.9–1.11, with the local count comparison of Lemma 8.2.4 and Proposition 8.2.5, pp. 143–146. It gives an equivalence for a single `OrdinaryPair` $P$ under explicit local hypotheses.

Choose bounded models $D,E$ of the ambient and endoscopic cameral tori. Use `PicardData` presentations $A,B$ for the two Lie orbits with the **neutral** integral models of $D,E$. These supply the fixed-point, orbit, integral and Lang comparisons and the finite twisted groupoids used in the counts. Fix an isomorphism $c$ from the twist coinvariants of the ambient Picard points to the cocharacter coinvariants of the ambient torus, and assume `A.HasWeightCoordinates c` as in `Langlands.Ngo.PicardWeight`.

`OrdinaryPair.IsParameter` singles out the Galois-fixed dual points $\xi$ with coordinates $\kappa$ in a lattice chart at the transfer of a framed endoscopic lift. For each such $\xi$ put $\omega_\xi(p)=\xi^{-1}(c([p]))$, using geometric Frobenius. With $q$ the cardinality of the finite field of $P$ and $r$ its intrinsic exponent from `OrdinaryResultant`, `MassComparison` asks for

$$
  \operatorname{weightedCount}_{A}(\omega_\xi)=q^r\operatorname{count}_{B}.
$$

Both sides use automorphism denominators. The right hand count has trivial character. The statement says this family of identities is equivalent to `P.Comparison`, the ordinary Lie orbital identity for every matching pair of Haar measures, allowed character and choice of resultant equation. It leaves the construction of the presentations and coordinates and the count identity itself open.
