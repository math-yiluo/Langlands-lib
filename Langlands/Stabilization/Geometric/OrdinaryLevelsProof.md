# Proof of coherence and generation across ordinary levels

`ordinaryLevels` proves [`OrdinaryLevelsStatement`](OrdinaryLevels.md).
The argument combines the invariant expansion of Arthur, *A stable trace
formula I. General expansions*, §2, (2.8), pp. 31–32, with the auxiliary
recursion of §7. The solution is unique under `OrdinaryFamily.Inputs`.
The conclusions about Levi induction hold for every supplied `Levels`
on this solution. In particular, the coordinatewise expansion
`InvariantFormula` is an input.

## One solution at all levels

First choose the unique extracted coordinates and the unique lower
inputs given by [`ordinaryRecursion`](OrdinaryRecursionProof.md).
For any two solutions, equality of
the invariant coordinates lets us compare the lower inputs in the same
coefficient system. Uniqueness there and proof irrelevance give equality
of solutions. Applying the recursion to the coordinates of any solution
also gives `OrdinaryFamily.Conclusions` for those coordinates.

For an enlargement at $S$, `Enlarged` identifies its full coefficient
case with a member of the solution in the elliptic range. Rewrite the
elliptic support of that member, for both the invariant and lower
coefficients, along this equality. The other clause of `Enlarged` says
that if $\mu\times k$ is elliptic at $S$, then $\mu$ is elliptic at the
original places. Together these give `EllipticInputs` for the group and
every proper Levi at all sufficiently large $S$.

For a proper Levi, `member` identifies its case with another member of
the solution. Apply the strict inequality of derived dimensions to the
components defining the two ranks. The decrease in twice the dimension
exceeds any possible change of the quasi-split indicator.

## From individual coordinates to a whole semisimple part

`discreteIndices_part` shows that each part meets only finitely many
indices of a discrete set for any family of bases of the distribution
spaces. If the part has a basis element, some test has
support meeting its locus, since otherwise localization would force the
basis element to vanish. Apply discreteness to that support and pull
back the finite set along the inclusion of the fibre. An empty fibre
requires no test.

Apply this result to the extended invariant indices $\Gamma^E$ and use
the inclusion $\Gamma\subseteq\Gamma^E$ from `orbitalSupport`. Now
[`invariantGeneration`](InvariantGenerationProof.md) gives support on
$\Gamma$ and membership of each invariant block in the span of the
ordinary generators. On a fixed part $p$ only finitely many ordinary
indices remain, so their thresholds in (2.8) can be combined. This gives
the equality of `invariantBlocks` and `block` for all sufficiently large
$S$ containing the original places, with a threshold depending on $p$.

## Generation and comparison throughout the recursion

With invariant generation at every setting, the restriction laws and
the compatibility of induction with transfer,
[`orbitalGeneration`](OrbitalGenerationProof.md) places the proper sum
and the residual in the span of the extended generators on each part.
The orbital clause of `ordinaryRecursion` uses the same hypotheses to
give the expansions and comparison criteria. Agreement of coefficients
on $\Gamma^E$ is equivalent to equality of the endoscopic form with the
supplied invariant form. In the quasi-split case, vanishing of residual
coordinates on $\Delta^E$ outside the stable basis is equivalent to
stability of the residual form. Finally `testMultipliers` gives orbital
local variation from the normalization, separation and finite order
hypotheses at each setting.
