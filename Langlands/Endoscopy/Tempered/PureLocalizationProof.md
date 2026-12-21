# Localization on simultaneous pure products

`Langlands.Endoscopy.Tempered.pureLocalization` proves
[`PureLocalizationStatement`](PureLocalizationStatement.md). The key point is
that the presentation used to compute a product may depend on the component,
while the global test must be common to all components.

Let $X$ be `Signs.X A cse`. The hypothesis
$\mathrm{InSum}(A,\mathrm{cse},p)\iff \alpha(p)\in T$ restricts the given
component equivalence to a bijection $\beta:X\simeq T$ by `Equiv.subtypeEquiv`.
Its value at $i$, viewed in the ambient component group, is $\alpha(i.\mathrm{val})$.
This works even if the summation range is empty.

Fix $i\in X$ and a simultaneous test $z$. Choose $z'$ from `D.PureTerms`
for this pair. Since the sources agree, the second part of
[`Family.compatible`](SimultaneousTestsProof.md) under `D.Inputs` identifies
the operator terms at $z$ and $z'$ and separately the endoscopic terms.
This allows both the extra finite set and the matching targets to change.

Apply `Family.products` at the extra set of $z'$. Its first equality
computes the trace on the source of $z'$, and its second computes the stable
value on the target of $z'$ for $i$. Each product lists the distinguished
place, the retained auxiliary places, the archimedean places and the extra
places in that order. Reading the two equalities from `PureTerms` backwards
therefore gives

$$
\begin{aligned}
 D.\mathrm{comparison}.\mathrm{operatorTerm}(i,z)
   &= C.\mathrm{op}(\beta(i),\mathrm{test}(z)),\\
 D.\mathrm{comparison}.\mathrm{endoscopicTerm}(i,z)
   &= C.\mathrm{endo}(\beta(i),\mathrm{test}(z)).
\end{aligned}
$$

These two identities supply the fields of
[`ComponentTerms.Localization`](ComponentLocalization.md) for $\beta$ and the
original test map. Both map identities follow by reflexivity. The argument
uses no equality between the two products and requires no vanishing sum.
