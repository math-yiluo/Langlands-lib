# The trace of a single connected constituent

This local comparison isolates the effect of the outer automorphism in
the discrete expansion of Arthur, *The Endoscopic Classification of
Representations*, §7.4, around (7.4.7)–(7.4.8). It is a derived
representation-theoretic lemma. It concerns a single occurrence before
regrouping the discrete terms.

For \(G=L.X\), the group `onIdentity` is the open subgroup \(H\) with the
restriction of the chosen Haar measure. `inside` restricts a test supported
on \(H\) to a test on \(H\). A `ComponentChoice` supplies either index one
or index two with a reflection as in `LocalGroup.Reflection`. Its `average`
is the original test in the first case. In the second case, restrict the
test to \(H\), take the arithmetic mean with its conjugate by the
reflection, and extend by zero to \(G\).

Assume regularity of the Haar measure. `LateComponentTraceStatement`
asserts that averaging leaves the value of every full irreducible
admissible character unchanged. If the irreducible admissible model \(a\)
embeds into the restriction of the full model \(\pi\), one constant
\(c\in\{1,1/2\}\) works for all identity-supported tests \(f\),

\[
   \Theta_a((\operatorname{average} f)|_H)=c\,\Theta_\pi(f).
\]

The assertion allows different universes for the two models. It makes no
claim that the unaveraged character of \(a\) is conjugation invariant.
