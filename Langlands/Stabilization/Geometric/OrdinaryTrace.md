# The full trace at one step of the ordinary recursion

`OrdinaryTraceStatement` gives the construction of (10.1) and (10.2)
in J. Arthur, *A stable trace formula I. General expansions*, §10,
p. 131, and the expansion of the difference (10.6) on p. 132. It uses
one `OrdinaryFamily.Solution` throughout, with the ordinary invariant
and transfer inputs of `OrdinaryRecursion`. In particular the auxiliary
groups here have the extensions, characters and tests of the coefficient
recursion. Each has smaller derived dimension or, for a non-quasi-split
source, can be the quasi-split step at the same derived dimension.

Fix the invariant full trace $I$ and, for each proper datum, the full
trace already constructed on its quasi-split auxiliary group. Their
residuals are the $S^{\widetilde G'}$ used in (10.1). The inductive input
`AuxiliaryTraces.Stable` says that each of these residuals kills the
stably null subspace. This is equivalent to existence of a unique
`GeometricTrace` at the current group with the prescribed invariant
form and with these residuals as the pullbacks of its auxiliary forms.
Uniqueness includes the linear transfer maps into the stable quotients,
which are required to respect the given matching relation. There is no
stability assumption on the current full trace.

For any such trace, $I^{\mathcal E}=I$ when $G$ is quasi-split. On
every system of matching tests, $I^{\mathcal E}(f)$ is the sum of the
smaller residual evaluations with the weights $\iota(G,G')$, plus
$S^G(f)$ in the quasi-split case. Matching tests exist by the transfer
hypotheses. This is the full trace equation, before any orbital
subtraction.

The last identity requires the coherent levels of `OrdinaryLevels`
and, separately, stability of the smaller **orbital** residuals in
`StableBelow`. It expresses
$$
(I^{\mathcal E}-I^{\mathcal E}_{\rm orb})(f)
-\epsilon(G)(S^G-S^G_{\rm orb})(f)
=\sum_{G'}\iota(G,G')
  (S^{\widetilde G'}-S^{\widetilde G'}_{\rm orb})(f').
$$
The second term on the left occurs only in the quasi-split case.
The orbital forms in this formula use the coefficients of the same
solution at the indicated settings. Stability of a smaller full trace
and stability of its orbital part are distinct hypotheses.
