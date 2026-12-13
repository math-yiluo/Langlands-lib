# Spherical compact slope traces for cyclic induction

`cyclicInductionSphericalSlopeTrace` proves `CyclicInductionSphericalSlopeTraceStatement` with independent universes for the two fields. It compares each partition separately and allows the two families of intertwiners to be chosen independently, subject to their signed rotation identities.

## Reduction to centered traces

Fix a partition of $s$ and write $j$ for one of its parts. Over $F$ its block has rank $rej$, and over $E$ the corresponding rank is $ej$. In `partitionFactors`, coprimality of $d$ and $e$ allows `cyclicPartitionGermNormalization` to identify the given twisted distribution with the one induced from column-normalized intertwiners on the centered Steinberg products. This applies to each of the two supplied families.

`inducedSlopeFactors` applies the twisted van Dijk formula to the test with the prescribed slope cutoff. The character is trivial on the determinants of the maximal compact subgroup by the norm kernel criterion. Thus the weighted constant term of the original test agrees with its normalized constant term. The slope cutoff passes through the constant term as the Levi cutoff. On a tensor this restricts each factor to the same slope, as shown by `cutLeviTensor`. Normalization on integral matrices identifies the Levi Haar measure with the product of the block measures, so the resulting twisted distribution on tensors is a product of the block traces.

## Comparison

The unramified extension has residue cardinality $q_F^r$, since the cyclic algebra has degree $r$. Its norm subgroup consists of the nonzero elements of $F$ whose orders lie in $r\mathbb Z$. The proof takes additive Haar measures giving the integer rings mass one. With these facts, `transferFactors` in `CyclicSphericalCompactEvaluation` compares the two products on normalized constant terms. It uses `CyclicSphericalBlockExpansion` for the simultaneous spherical decomposition and the single-block calculation from `CyclicSphericalRowTrace`, `CyclicSphericalRowVanishing` and `CyclicSphericalJacquetTensor`. The prescribed slope selects the respective orders $rdj$ and $dj$. The argument uses the order of each scaling element, so it leaves its unit factor unrestricted.

## Source

J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), II.3, printed p. 857, V.11, pp. 877–878, and VIII.2–3, pp. 892–894. The corollary on p. 894 uses $a=ds$ in these parameters. The argument here computes the compact traces via normalized Jacquet distributions and Satake characters. It is independent of the germ comparison of VIII.4.
