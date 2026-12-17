# Geometric inertia of a Deligne–Mumford stack

`GeometricInertiaStatement` concerns a Deligne–Mumford stack \(F\) over
a scheme \(S\). Assume that for each pair of objects over a scheme \(T\)
the algebraic space representing the diagonal fibre is quasi-compact
over \(T\). In particular, `IsSeparatedStack` suffices by quasi-compactness
of a proper morphism. For any algebraically closed field \(K\) with a
map \(\operatorname{Spec}K\to S\), the set of arrows \(x\to y\) in the
fibre groupoid is finite. Taking \(x=y\) gives finite geometric inertia.

This consequence of the étale atlas definition is used in counting
fixed objects with automorphism denominators in the stack setting of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.1–3,
pp. 136–137. It is independent of the finite field and Frobenius.

To derive the finiteness, lift \(x\) to a \(K\)-point of an étale atlas
\(U\to F\), fixing its identification with \(x\). Composition gives a
map from the diagonal fibre at \((x,y)\) to \(U\times_F y\) which is
injective on \(K\)-points. The target admits a surjective étale chart
by a scheme étale over \(K\). A quasi-compact scheme chart of the
diagonal fibre has finite image in this target. Indeed, after pulling
back the target chart one can take finitely many quasi-compact opens
whose images cover the source chart, since étale maps are open.
Each maps into a finite subset of the discrete étale scheme, whose
points are rational over \(K\). Surjective étale charts lift geometric
points, so this bounds the entire arrow set.
