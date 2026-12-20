# The centre meets every geometric component of the Kostant pullback

`Langlands.Ngo.kostantCentralizerComponents` proves
[`KostantCentralizerComponentsStatement`](KostantCentralizerComponents.md).
It applies the component and connectedness results of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§2.3, Proposition 2.3.1 and Corollary 2.3.2, p. 32, to the Kostant section
\(\epsilon\colon\mathfrak c\to\mathfrak g\).

## The centre map and its pullbacks

Write \(I\) for the stabilizer group of the adjoint action on the Lie scheme
and \(J=\epsilon^*I\). The theorem
[`regularCentralizerConnected`](RegularCentralizerConnectedProof.md)
gives `center G ≤ b.kernel`. For any representative \(z\colon Z\to G\)
of the scheme-theoretic centre this defines the map
\(f\colon Z_{\mathfrak c}\to J\) called `centerToRegularCentralizer`.
The first two conclusions of the family theorem give the required
identities. Composing \(f\) with the inclusion of \(J\) gives
\(z_{\mathfrak c}\). For every \(a\colon T\to\mathfrak c\) the square

\[
\begin{array}{ccc}
a^* Z_{\mathfrak c}&\xrightarrow{a^* f}& a^*J \\
\downarrow d && \downarrow e \\
Z_T &\xrightarrow{g}& I_{\epsilon\circ a}
\end{array}
\]

commutes. Here \(g\) is `centerToFibre` for the composite, and \(d,e\)
are the two `pullbackComparison` isomorphisms identifying iterated
pullbacks with direct ones.

## Geometric components and connectedness

By [`regularOrbit`](RegularOrbitProof.md) the orbit of the section lies in
the regular open. Evaluating the orbit map at the identity of \(G\) gives
`SmoothSectionOrbit.range_section`, so the section itself lands there.
For any algebraically closed extension \(K/k\) and any \(K\)-point \(a\)
of \(\mathfrak c\), apply
[`lieRegularGeometric`](LieRegularGeometricProof.md) at the unique point of
\(\operatorname{Spec} K\). The topological Krull dimension of
\(I_{\epsilon(a)}\) is the rank of the character lattice of the pinned torus.
This works even when \(\epsilon(a)\) is not semisimple.

With this dimension equality, the given split pinning over \(k\) and its
`GoodCharacteristic` hypothesis,
[`regularCentralizerComponents`](RegularCentralizerComponentsProof.md)
gives surjectivity of \(\pi_0(g)\). To lift a component \(c\) of \(J_a\),
`surjective_of_square` chooses \(v\) with \(\pi_0(g)(v)=\pi_0(e)(c)\) and
returns \(\pi_0(d^{-1})(v)\). Applying \(\pi_0(e^{-1})\) to this equality
and using \(e^{-1}\circ g=(a^* f)\circ d^{-1}\) on representatives shows
that the lift maps to \(c\). This proves surjectivity for the actual pullback
of \(f\).

If \(Z\) is connected, the same dimension equality and ground-field pinning
let `regularCentralizerConnected` give connectedness of both
\(I_{\epsilon(a)}\) and \(J_a\).
