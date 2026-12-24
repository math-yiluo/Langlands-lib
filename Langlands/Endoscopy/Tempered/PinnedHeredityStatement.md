# Restriction of the simple-root character in Whittaker heredity

The use of heredity in the proof of AGIKMS Theorem D.2.1 calls for a
Whittaker datum inherited by the inducing Levi. `PinnedHeredityStatement`
reduces this comparison to identities between individual simple-root
coordinates for a specified rational lift.

Let \(k\) be a nonarchimedean local field of characteristic zero. Let
\(G\) be connected reductive and \(T\) a maximal split torus. A generic
cocharacter \(\nu\) specifies positive relative roots, simple roots
\(\Delta\) and the minimal radical \(U\). A dominant cocharacter
\(\zeta\) determines the standard parabolic \(P=MN\). Subgroups used for
representations are taken on rational points.

`SimpleCoordinates` gives an additive coordinate \(c_a:U\to k\) for
each \(a\in\Delta\), surjective on the \(a\)-root group. Under
conjugation by \(\tau(t)\) its value is multiplied by
\(t^{\langle a,\tau\rangle}\) for every cocharacter \(\tau\) of \(T\)
and \(t\in k^\times\). Assume that these coordinates are continuous.
Use a single continuous nontrivial unitary additive character \(\psi\)
of \(k\) and set
\[
  \chi(x)=\psi\left(\sum_{a\in\Delta} c_a(x)\right).
\]
Then \(\chi\) has open kernel and is nontrivial on every simple root
group.

Let \(w\) satisfy `Aligned` for \(\nu,\zeta\). The condition `Compatible`
requires that whenever \(a,b\in\Delta\), \(wa=b\) and
\(\langle b,\zeta\rangle=0\), one has
\(c_a(w^{-1}xw)=c_b(x)\) for \(x\) in the \(b\)-root group with both
arguments in \(U\). For each such lift, `InducedWhittaker.Cells` holds
with the usual projection and positive half modulus of \(P\), and with
Levi character the restriction of \(\chi\) to \(U\cap M\). The existence
of the coordinates and of a compatible lift is left as input.
