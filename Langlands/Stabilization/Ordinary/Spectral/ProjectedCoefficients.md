# Coefficients of a projected ordinary trace

In *A stable trace formula* I, §3, (3.6), Arthur expands the discrete
distribution with a fixed central character. In III, §9, pp. 131–132,
he compares character expansions to identify the coefficients in Global
Theorem 2(a). This module derives a uniqueness criterion at the level of
the weighted unitary trace families in `TraceFormula.Ordinary.ProjectedTrace`.
It does not identify a particular trace family with Arthur's discrete
distribution or construct an endoscopic expansion.

## The expansion

Let \(H=G(\mathbb A_F)^1\) with Haar measure \(m\), where \(G\) is affine
and locally of finite type over a number field \(F\). Take an ordinary
`TraceFamily` \(P\), a set \(s\) of irreducible unitary classes, a subgroup
\(Z\le H\), a subgroup \(\Gamma\le Z\), a character \(\zeta\) of \(Z\)
and a measure \(\nu\) on \(\Gamma\backslash Z\). Let \(S\) be the elements
of \(s\) with character \(\zeta\) on \(Z\). For a family of lifts
\(f_t\in C_c(H,\mathbb C)\) and a set of indices \(V\),
`GivesProjectedExpansion` requires the following for every \(t\in V\).

* Each \(\pi\in S\) with \(b(\pi)\ne 0\) acts on \(f_t\) by a trace-class
  operator.
* The family \(b(\pi)\operatorname{tr}\pi(f_t)\), indexed by \(S\),
  has sum `P.projected s Γ ζ m (lift t) ν`. This uses `HasSum`, so
  summability is part of the condition.

Assume \(Z\) is central, \(\Gamma\) acts trivially on all ambient
representations, \(\nu\) is a right translation invariant Borel probability
measure, and \(\zeta\) is continuous and trivial on \(\Gamma\). Assume
`P.Estimated` for \(s\) on each of the lifts in \(V\).
Then `coefficient_givesProjectedExpansion` proves the condition for
\(b=P.\mathrm{coefficient}\) using `TraceFamily.traceable` on the support
and `TraceFamily.projected_expansion_all` for the sum.

## Uniqueness on the selected spectrum

For `givesProjectedExpansion_iff` assume also that \(G\) is smooth of
relative dimension \(d\), and assume `NormOneDetectionStatement` and
`NormOneSquareStatement`. Take a right invariant measure on \(Z\) and
a measure on \(Z\backslash H\) compatible with it and \(m\). Require the
central projections of the lifts in \(V\) to cover the projections of
`D.normOne` for the given `TestCompacts` \(D\). Then \(b\) gives the
projected expansion exactly when \(b(\pi)=P.\mathrm{coefficient}(\pi)\)
for all \(\pi\in S\).

The proof first restricts both sums to the union of the two coefficient
supports inside \(S\). The omitted summands are zero. On the union,
traceability comes from at least one of the two expansions. Thus
`normOne_independentOn_of_lifts` applies, and `coeff_eq_of_independentOn`
identifies the two coefficients there. Off the union in \(S\), both
coefficients vanish. The converse substitutes the equality on \(S\)
in the expansion of the trace family. No coefficient outside \(S\) is
determined.
