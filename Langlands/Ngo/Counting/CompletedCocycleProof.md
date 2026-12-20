# Descent of every Frobenius conjugator

`completedCocycle` proves [the completed cocycle
statement](CompletedCocycle.md) `CompletedCocycleStatement`, the ambient
cohomology calculation behind Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 8.2.6 (printed p. 144). Ngô concludes there that the class
has trivial image in \(H^1(F_v,G)\) because its representative is
\(\sigma\)-conjugate to the neutral element in \(G(\bar F_v)\). The
statement proved here makes this passage precise in both directions for
cocycles trivial on inertia.

Let \(D\) be a lift of geometric Frobenius. For a left cocycle \(z\)
trivial on inertia \(I\), expand \(z(iv)\) and \(z(v(v^{-1}iv))\).
Normality of inertia gives \(i(z(v))=z(v)\), so all its values can be
mapped to the completion by \(j\). If a cochain \(u\) carries \(z\)
to another such cocycle \(w\), then the relation at \(i\in I\) forces
\(u\) to be inertia fixed. Applying \(j\) to the relation at \(D\)
gives the required conjugator.

Conversely, take a conjugator \(g\) over the completion. The cocycle
law and compatibility of \(j\) with Frobenius \(s\) give by induction
\[
 j(w(D^n))=g^{-1}j(z(D^n))s^n(g).
\]
The sets on which \(z\) and \(w\) take value one are open subgroups.
By compactness their intersection contains \(D^n\) for some positive
\(n\) (`ProfiniteCohomology.exists_pow_mem_of_isOpen`). The displayed
equation gives \(s^n(g)=g\). By the periodic point description in
`completedPointDescent` there is an inertia invariant \(u\) with
\(j(u)=g\), unique because \(j\) is injective. Injectivity also gives the
cochain relation at \(D\). Induction and triviality on inertia extend it
to every \(D^m i\). These elements are dense by the Frobenius lift
property from `completedPoints`. Local constancy extends the equality to
every element of the absolute Galois group.

For the local constancy of the orbit of \(u\), the coordinate map of
the point is fixed over a finite subextension by
`IdentityComponent.exists_finite_fixing_algHoms`. Its fixing subgroup
is open, and coordinate evaluation is injective.
