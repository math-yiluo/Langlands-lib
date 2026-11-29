# Pullback of a coefficient map along a root

Let \(\Lambda\) be a commutative condensed ring. For a base map
\(g\colon X\to S\), a scheme \(P\) over \(X\) and a scheme \(Q\) over
\(S\), a map \(s\colon P\to Q\) over \(S\) pulls coefficient functions
on \(Q\) back to \(P\). Let \(i\) be a map from a coefficient module
\(M\) on \(S\) to the direct image of the regular module on \(Q\). The
composite of \(i\) with this pullback is a map into the composite
pushforward along \(P\to X\to S\), and it has an adjoint along \(g\).
This defines `condensedRootPullbackMap`, a map from \(g^*M\) to the
direct image to \(X\) of the regular module on \(P\).

The adjoint of this map along \(P\to X\) is evaluation of \(i\) at
\(s\), preceded by the inverse comparison for the two pullbacks; this
is `condensedRootPullbackMap_adjoint`. The proof uses the conjugacy of
the composition comparisons for pullback and pushforward and the
composite adjunction.

Pullback of coefficient functions along a map of schemes over \(X\)
commutes with the comparison for composite pushforwards along \(g\)
(`condensedPull_map_over`). This follows from associativity and
naturality of the pushforward comparisons.

The theorem `condensedRootPullbackMap_eigenmap` has the following
inputs. A finite commutative additive group \(G\) acts on \(P\) by
automorphisms \(\sigma_a\) over \(X\), and maps
\(\tau_a\colon Q\to Q\) over \(S\) satisfy
\(s\circ\sigma_a=\tau_a\circ s\). For an additive character \(\chi\)
of \(G\) with values in the global sections of \(\Lambda\), the map
\(i\) satisfies the eigenrelation: its composite with pullback along
\(\tau_a\) is \(\chi(a)\,i\). Finally, the adjoint of \(i\) along
\(Q\to S\) is an isomorphism. The conclusion is that the pulled-back
map is an eigenmap for \(\chi\) on \(P\) over \(X\) in the sense of
`CondensedEigenmap`. Linearity of pullback and of its adjunction
transports the eigenrelation. Since the adjoint of \(i\) is invertible,
evaluation of \(i\) at \(s\) is invertible, and the adjoint formula
above gives the invertible adjoint of the pulled-back map. The
eigenrelation alone does not give this invertibility; the hypothesis
on the adjoint of \(i\) is used.
