# Global Theorem 1 implies Global Theorem 1′

`GeometricCorollaryStatement` assembles the geometric implication in
Arthur, *A stable trace formula I. General expansions*, §10, Corollary
10.4, p. 141, with the form of the conclusion in §7, pp. 94–96. The
coefficient differences used here are (10.10) and (10.11) of Proposition
10.3, pp. 137–141. The reference to Proposition 10.2 immediately before
the corollary on p. 141 is read in light of these two formulas.

## Hypotheses

Work with a solution of the coefficient recursion on a system closed under
proper auxiliary groups, with the support hypotheses `CoefficientSystem.Inputs`.
The rank for this recursion is twice the derived dimension plus one in
the non-quasi-split case. Thus a quasi-split auxiliary group of the same
derived dimension can occur at a smaller rank for a non-quasi-split group.
At every setting `OrdinaryData` requires the restriction laws, discreteness
of the extended invariant indices on bounded supports, elliptic input and
projection of the ordinary elliptic sets, and the invariant expansion (2.8).
`InductionTransfer` requires compatibility of proper transfer with stable
induction on the indicated auxiliary groups.

Fix one setting. `ComparisonInputs` requires orbital local variation,
discreteness for the extended endoscopic basis indices, and the inputs of
`LeviCoefficientFormula` on each fixed test for sufficiently large $S$.
These include the smaller stable expansions on the proper auxiliary groups,
ordinary evaluation on constant terms in the quasi-split case, the weight
and local transfer identities, the unramified inputs and the support and
admissibility conditions of `GapData` and `CoefficientInputs`.
`EndoscopicLevelFormsStatement` supplies full-group expansions and the
auxiliary pairing. Global Theorem 1 on admissible indices is assumed at
large $S$ for this setting and all its proper Levi subgroups. The
projection of a stable product to the first factor must be stable. The
largeness conditions `largeΓ` and `largeΔ` specify admissibility for the
products needed to use the elliptic comparison. Thresholds can depend on
the original index.

The finite sets $V_{\rm ram}(G,\zeta)$ and $V_{\rm fund}(G)$ are supplied
separately and their union must be contained in $V$. A reduction of $V$
must retain that bound for the given input or supply new good-place results
allowing the corresponding exceptional sets to be reduced. The local and
product hypotheses are required for the new enlargement as well.

## Conclusions

The coefficient formulas hold simultaneously on the extended orbital
indices of each fixed semisimple part for all sufficiently large $S$.
Global Theorem 1′ consists of equality of invariant and endoscopic
coefficients on $\Gamma^{\mathcal E}$ and, for quasi-split $G$, vanishing
of $b^G$ on $\Delta^{\mathcal E}\setminus\Delta$. Consequently the
endoscopic and invariant orbital forms agree, and the quasi-split residual
orbital form kills all stably null tests.

`PartComparison` gives the equality of distributions separately in each
`DistributionBasis` part $p$ (geometric conjugacy of semisimple lifts,
with the central convention of `stablePart`). For quasi-split $G$ the
residual block is the invariant block minus the proper sum on $p$. Its
kernel contains the stably null subspace and all its coordinates outside
the stable basis vanish. The statement concerns the specified bases and
hypotheses, with no assertion of invariance under changing hyperspecial
choices.
