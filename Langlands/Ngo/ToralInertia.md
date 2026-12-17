# Inertia along a root

For a root form \(a\), the inertia condition on \(g\) means that
\(a\mid gx-x\) for every toral polynomial \(x\). The reflection in this root
satisfies the condition by `root_dvd`. The lemma `inertia` shows, under the
specified nonvanishing, separation, faithfulness and group order hypotheses,
that the only possibilities are this reflection and the identity.

The element \(g\) permutes root forms and sends \(a\) to a multiple of itself.
Root separation up to opposition forces \(ga=\pm a\). When \(ga=a\), induct
on total degree. If \(x-gx=ay\) is nonzero, then \(y\) has smaller degree,
since \(a\) is homogeneous of degree one and \(g\) preserves the degree
filtration. Hence \(y\) and therefore \(x-gx\) are fixed by \(g\). Iterating
the action of \(g\) as many times as the order of the Weyl group shows that
this order annihilates \(x-gx\), which must vanish. Faithfulness gives \(g=1\).
When \(ga=-a\), composing with the reflection reduces to the preceding case.

The reflection has order two already on the lattice. Thus for any given root
the assumption on the Weyl group order implies that two is a unit. This step
requires no additional characteristic restriction in the absence of roots.
