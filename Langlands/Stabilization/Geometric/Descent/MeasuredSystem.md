# Rational descent on the full ordinary basis

Arthur's *A stable trace formula II. Global descent formulas*, §1, (1.4)
starts with an admissible ordinary elliptic label. The ordinary indices
in the endoscopic comparison of §2 range over the extended elliptic set.
This module explains how the invariant formula extends by zero outside the
ordinary elliptic subset, under the same descendant row hypotheses.

`MeasuredSystem` fixes a simultaneous solution of the recursion of
*A stable trace formula I. General expansions*, §7, (7.1)–(7.4), and
requires membership of the ambient and all contributing descendant cases.
The levels contain the integral levels almost everywhere and are hyperspecial
outside the finite set $S$, which contains the archimedean places. The
kernel character is trivial on bounded subgroups outside $S$. Assume the
rational component ratio and unipotent boundedness statements. At every
nonzero quotient weight the data include a bounded elliptic representative
and a measured slice, in particular the level (1.5), the Jordan data,
measure comparisons and raw formulas on the corresponding pairs. The
ambient projection from I, (2.4), (2.6) is required only when the given
label lies in $\Gamma_{\rm ell}$. No existence of such a system is asserted.

`InvariantTerm.Rows.mem_Γell` starts from a nonzero descendant coefficient
in the local component orbit. The projected formula produces a row at this
label. The row descent lemma identifies its ambient orbital label with the
specified basis label. The fixed rational Jordan pair gives its semisimple
part, which is elliptic by `elliptic_iff_isElliptic`. Consequently the
ambient label is in $\Gamma_{\rm ell}$. Contraposition gives `value_zero`
by vanishing of every summand in the normalized orbit sum.

Assume also the unipotent outside-level, rational ratio, central projection
and class statements. `rows` constructs complete rows for `sum` and
`inner_zero` applies the preceding argument at every contributing class.
`descent` uses `InvariantDescentStatement` and the raw projection on the
ordinary elliptic set. Off that set the support condition of the ambient
solution makes the left side zero and `inner_zero` makes the weighted
support empty. In both cases the weighted support is finite and the
invariant coefficient equals the rational descent sum.
