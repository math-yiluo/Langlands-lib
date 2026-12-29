# Integral Jordan factors in a corrected source chart

`IntegralJordanStatement` combines the rationality argument of Waldspurger,
*L’endoscopie tordue n’est pas si tordue*, 15 May 2006 manuscript, §5.2
(1), (2), (4), pp. 55–56, with the integral input for §§5.5–5.8.
It concerns the source unit in the chart of `SourceLevel`. In particular,
the level \(K\) consists of the integral points of a reductive model, is
preserved by the chart automorphism \(\alpha\), and has volume one.
The base field has characteristic zero and satisfies `WaldspurgerGroupBound`
for the source group.

Write \(p\) for the residue characteristic. Over a finite Galois extension
\(E/F\) with the indicated compatible valuation and module topology, take
an integral \(t\) and an \(F\)-automorphism \(\tau\) acting on the model
such that \(\tau_E=\operatorname{Int}(t)\alpha_E\). Assume that \(\tau\)
and the elements \(\sigma(t)t^{-1}\) are killed respectively by positive
integers \(a,b\) prime to \(p\). These are explicit chart hypotheses.
The argument applies to any such correction, including the situation
of §5.2 with a finite unramified extension. It does not construct the
correction or the bounds on its orders.

In \(G(E)\rtimes\langle\tau\rangle\), with the second factor discrete,
the ordinary inclusion \(i\) and the twisted map
\(j(\delta)=(\delta_E t^{-1},\tau)\) give a `TwistedRealization`.
The ambient group is Hausdorff and topological. If the raw **full**
orbital integral of the unit at a strongly regular point is nonzero, the
character kills its full rational stabilizer and the orbit meets \(K\).
This support assertion uses the zero convention for a character that
does not descend and the description of the unit as the indicator of \(K\).

For each \(\delta\in K\), \(j(\delta)\) generates a relatively compact
subgroup. There is a unique commuting decomposition \(\delta=g\xi\)
in the twisted space with \(j(\xi)\) of prime-to-\(p\) order and
\(g^{p^n}\to 1\). Both factors are integral. The decomposition is
equivariant under rational conjugation, and the stabilizer of \(\delta\)
is the intersection of the stabilizer of \(\xi\) with the centralizer of
\(g\). Every exponent killing \(j(\xi)\) kills the scheme automorphism
\(\operatorname{Int}(\xi)\alpha\). This automorphism extends to the model
by an isomorphism and admits a connected fixed subgroup.

The integral conclusions use `Weighted.PinnedModelStatement` and
`Weighted.PinnedJordanStatement`. The action and connected fixed group
are the inputs to `JordanDescentStatement` furnished here via the model
comparison and `Weighted.JordanLogarithmStatement`. The statement does
not identify orbital measures at different representatives.
