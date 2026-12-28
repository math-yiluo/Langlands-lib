# Changing the root bases for regular extensions

In the archimedean gallery reduction for AGIKMS v3, §1.7 and Theorem 1.8.1, one may establish regularity using one family of root volumes and compute the Whittaker comparison using another. This is a consequence of uniqueness of the quotient measure up to scale and linearity of the unnormalized integral.

For nonzero invariant quotient measures $\mu$ and $\eta$ finite on compact sets, `ByIntegral.changeVolume` writes $\eta=q\mu$ with $q>0$ by `quotientScale_spec`. It applies `ByIntegral.smul` with multiplier constant one. Thus the same meromorphic scalar is used and the regular family is multiplied by $q$.

For root bases $B,C$ with nonzero parameters $r,s$, `C.volumeRatio B s r i j` is the quotient scale of the new measure from $C,s$ relative to the old measure from $B,r$ for the ratio from label $i$ to label $j$. The measure hypotheses above hold for each pair. `normalizes_changeBases` compares the rescaled continuation with the one in the new ratio integral by `RatioIntegral.normalizes_of_integral`. `RootBases.changeBases` applies this to every pair with the same `RatioMultiplier`. Its result is a `Normalization`, a choice of regular families for the continued integrals. Inversion between opposite operators is outside this assertion.
