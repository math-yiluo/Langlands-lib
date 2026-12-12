# Time averages of resolvent wave operators

For a positive bounded Hilbert space operator \(S\) of dense range, a real
coefficient \(b\), and a continuous compactly supported time profile
\(f:\mathbb R\to\mathbb C\), `Langlands.Analysis.ResolventWave.average` applies
the Bochner integral
\[
v\longmapsto \int_{\mathbb R} f(t) W_b(t)v\,dt
\]
of the strongly continuous wave \(W_b\) from
`Langlands.Analysis.ResolventWave`. The pointwise wave bound from that module
gives a linear operator bounded by the integral of
\(\lvert f(t)\rvert \cosh(\lvert t\rvert\sqrt b)\). Moving a bounded operator
through the integral shows that the average commutes with every bounded
operator commuting with \(S\).

For smooth \(f\) the average satisfies
\[
\operatorname{average}(f)= S\,\operatorname{average}(bf-f'').
\]
On a vector \(S^2v\), the integrand is the weighted displacement at \(v\).
The resolvent wave identity expresses the second derivative of \(S\) times
that displacement as \(bS-I\) times the displacement. Two integrations by
parts give the identity on the range of \(S^2\), and density extends it to the
Hilbert space. The profile \(bf-f''\) is smooth and its topological support is
contained in that of \(f\). Iteration proves that the average factors through
every natural power of \(S\).
