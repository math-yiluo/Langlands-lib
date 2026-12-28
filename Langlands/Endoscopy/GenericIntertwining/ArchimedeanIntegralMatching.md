# Matching regular extensions of Weyl integrals

This module relates the prescribed smooth integral data in `ArchimedeanIntegralData` to the regular meromorphic families used for the two comparisons in AGIKMS v3, Theorem 1.8.1. It derives a change of normalization for the same family from the scaling of a Weyl integral and the meromorphic identity principle.

`IntegralData.RegularNormalization` requires a `ByIntegral` presentation with the prescribed measure and multiplier. In particular the family is regular on the imaginary axis by `ByIntegral.regular`. `IntegralData.byIntegral` obtains this condition by forgetting the smoothness and the choice of continuation in `Normalizes`.

Suppose a family has a `ByIntegral` presentation for measure $\mu$ and scalar $c$, and $I$ matches this pair. Thus $I$ has measure $r\mu$ for $r>0$, and $r$ times its multiplier agrees with $c$ on a nonempty open set. `Matches.byIntegral` scales the unnormalized family by $r$, uses `FromIntegral.smul` for its integral on the chamber and extends the agreement of the normalized operators from the open set by meromorphic uniqueness. The resulting `RegularNormalization` for the same normalized family uses the measure and scalar of $I$. This argument makes no smoothness assertion about the original family.

`matches_smul_iff` shows that matching $d\eta$ and $c$ is equivalent to matching $\eta$ and $dc$ for $d>0$. The witnesses for the relative measure change by $d$ and its inverse. `SplitWalls.matches_coordinates` gives this equivalence for the coordinate quotient and the determinant correction of `ArchimedeanSplitCoordinates`. `matches_roots` uses the transported root volume, so that only the product of the crossed wall scales remains. Its positivity follows from nonvanishing of the split measure.
