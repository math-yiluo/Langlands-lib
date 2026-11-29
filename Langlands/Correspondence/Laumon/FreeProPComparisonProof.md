# Free pro-`p` groups: proof of the comparison statement

Module `Langlands.Correspondence.Laumon.FreeProPComparisonProof` (namespace
`Langlands.Henniart.Laumon`). The theorem `freeProPComparison : FreeProPComparisonStatement.{u}`
proves the statement `FreeProPComparisonStatement` of
`Langlands.Correspondence.Laumon.ProPCoverComparison`. This is Katz, *Local-to-global extensions
of representations of fundamental groups* (Ann. Inst. Fourier 36 (1986)), (2.3.7) and
(2.3.8.1)–(2.3.8.2), pp. 96–97, after Shatz, *Profinite groups, arithmetic, and geometry*,
Chapter III, Theorem 15 and Proposition 23.

For a prime `p` the proof proves the three conjuncts separately, each by one theorem:

1. **Freeness of `G(p)`.** Let `G` be a profinite group with
   `Subsingleton (continuousCohomology 2 (TopRep.of (ContRepresentation.trivial (ZMod p) G
   (ULift.{u} (ZMod p)))))`. The hypothesis is made an instance, and
   `isFreeProPGroup_maximalProPQuotient` (module
   `Langlands.Correspondence.Laumon.FreeProPLifting`) shows that `maximalProPQuotient p G` is
   free pro-`p`. That theorem needs only compactness of `G`. It combines the central-extension
   lifting theorem `Langlands.Continuous.exists_lift_of_subsingleton_two` (module
   `Langlands.Cohomology.Continuous.CentralExtensionLifting`), the lifting criterion
   `isFreeProPGroup_of_hasCentralLifts` for freeness (Katz (2.3.5), criterion (3)), and the
   convergent lifting `Langlands.ProP.exists_lift_tendsto_one` (module
   `Langlands.GroupTheory.ProfiniteConvergentLift`).
2. **Characters of `G(p)`.** For a continuous `ψ : G →ₜ* Multiplicative (ZMod p)`,
   `existsUnique_continuousMonoidHom_maximalProPQuotient` (module
   `Langlands.Correspondence.Laumon.MaximalProPQuotient`) gives the unique continuous `χ` on
   `maximalProPQuotient p G` with `χ (QuotientGroup.mk g) = ψ g`. It applies to every discrete
   `p`-group target. Here the target `Multiplicative (ZMod p)` is a `p`-group by
   `IsPGroup.of_card`, since it has cardinality `p`
   (`Langlands.ProP.nat_card_multiplicative_zmod`).
3. **Maps of free pro-`p` groups.** For a continuous `φ : G₁ →ₜ* G₂` between free pro-`p`
   groups, `freeProP_bijective_iff_and_surjective_iff` (module
   `Langlands.Correspondence.Laumon.FreeProPMaps`) is exactly the required pair of
   equivalences.

The hypotheses `T2Space G` and `TotallyDisconnectedSpace G` in parts 1 and 2 of the statement
are not needed by these theorems.
