# Transport of the recursive toral label

`pairedToralLabel` proves [`PairedToralLabelStatement`](ToralLabel.md).
Let \(\psi:A\to B\) be a rational isogeny and let \(P\) be a `GradedField`
with valued field \(K\) and graded coefficient field \(k\). Assume that
both character lattice indices and \(2\) are units in each field.
Write \(j_K,j_k\) for the two maps `toralTransport`.

The map \(j_K\) preserves and reflects regularity for all ambient roots.
For every point \(X\) and list \(l\), \(X\) has label \(l\) if and only if
\(j_K X\) has the label obtained by replacing each \((r,Z)\) in \(l\)
by \((r,j_k Z)\). This compares the graphs of the recursions before
passing to Weyl orbits. It requires neither existence nor uniqueness of
labels. The [statement page](ToralLabel.md) explains the relation to
Waldspurger's recursion and Halleck-Dubé's toral comparison.

## Leading terms

Write \(n\) for the product of the two lattice indices. The maps \(f,g\)
of [`clearedCharacterMaps`](../../Ngo/Nonstandard/DenominatorProof.md)
are integral representatives of \(n\psi^*\)
and \(n(\psi^*)^{-1}\). On the graph of the rational pullback,
`toralTransport_eval` identifies evaluations by the defining property of
[`characterComparison`](../../Ngo/Nonstandard/CharacterComparisonProof.md).
Consequently for the transported point \(X'=j_K X\),
\[
   nX'(x)=X(fx),\qquad nX(y)=X'(gy).
\]
The same equations hold for vectors in the graded coefficient field.

To cancel \(n\) in a leading term at depth \(r\), suppose \(nu\) has
valuation at least \(r\). If \(u\) had valuation \(s<r\), reduction of
\(nu\) in degree \(s\) would vanish. Additivity and invertibility of \(n\)
in the graded field would force the reduction of \(u\) there to vanish,
contradicting the kernel formula. Applying this cancellation lemma,
`piece_cancel`, to the two evaluation equations gives the separate
theorem `toralTransport_piece_iff`. For every rational depth \(r\),
\[
  (\forall y\in X_A^*,\ X(y)\in P_r)
  \quad\Longleftrightarrow\quad
  (\forall x\in X_B^*,\ X'(x)\in P_r).
\]
This equivalence holds even when no leading vector is specified.

Once \(u\in P_r\), one can reduce \(u\) at \(r\) and cancel \(n\)
in \(k\). This proves `graded_cancel` even for a
filtration with only additive reduction maps. Applying this argument to
the two evaluation equations gives `leading_iff`. Invertibility of the
transport on vectors preserves the nonzero condition.

## Reflections and projections

`exists_matching_lines` uses
[`rootScaling`](../../Ngo/Nonstandard/RootScalingProof.md) to obtain a
bijection of roots matching their rational lines. By
[`reflectionComparison`](../../Ngo/Nonstandard/ReflectionComparisonProof.md)
the corresponding reflections intertwine the rational pullback.
More generally, for any integral automorphisms \(a,b\) intertwining this
pullback over \(\mathbf Q\), injectivity of rationalization gives
\(af=fb\) and \(bg=ga\) on the lattices. Cancelling \(n\) in the first
evaluation equation gives `toralTransport_comp`,
\(j_K(X\circ a)=(j_K X)\circ b\).

A point vanishes on a root exactly when precomposition by its reflection
fixes the point. One implication follows from the reflection formula.
For the other, evaluation on the root gives equality to the negative,
and \(2\) is a unit. Applying `toralTransport_comp` to the reflections
therefore gives `toralTransport_zero_iff` for matching roots, both on
the original field and on graded vectors. This proves regularity in both
directions and identifies the sets of remaining roots after each step.

The first condition on a projected vector \(Y\) is vanishing of \(X-Y\)
on the remaining roots. The second is vanishing of \(Y\) on all characters
fixed by their reflections. For the second condition, \(f\) takes each
fixed character to a fixed character, so the first evaluation equation
and cancellation transport the condition forward. The same argument
with \(g\) gives the converse. This proves `projection_iff` without a
choice of splitting of the integral lattice.

Induction on the list now proves `steps_iff`. For the empty list the
transport detects the zero point and the root bijection detects the
empty set. For a nonempty list, use the leading term comparison and the
projection comparison. Surjectivity of transport allows the existential
quantifier over the next vector on either side to range over exactly the
same choices. Starting with every root and adjoining regularity gives the
claimed equivalence.
