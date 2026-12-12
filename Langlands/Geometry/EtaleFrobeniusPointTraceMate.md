# The mate of a trace on a point fibre

Let \(g\colon Y\to X\) be a morphism of separated finite-type schemes over
\(\Omega\), with a rational point \(z\) of \(Y\) such that \(z\) and the
identity of \(\operatorname{Spec}\Omega\) exhibit the fibre of \(g\) at
\(x=gz\). For bounded constructible realized complexes \(K\) on \(Y\) and
\(M\) on \(X\), let \(t\colon g_!K\to M\), with exceptional mate
\(t^\flat\colon K\to g^!M\).
`PointFibreTraceMateStatement` identifies \(z^*t^\flat\) followed by
`pointFibreCounit` with the composite

\[
z^*K \longrightarrow (\mathrm{id})_!z^*K
     \longrightarrow x^*g_!K \xrightarrow{x^*t} x^*M.
\]

The first arrow is the inverse of the identity comparison and the second
is inverse compact-support base change.

The proof `pointFibreTraceMate` is a consequence of the naturality of the
adjunction hom equivalence. The generic `baseChange_homEquiv_comp` pastes
inverse base change with the pullback of the counit and uses naturality
of inverse base change at \(t^\flat\). The counit composed with the
left adjoint applied to \(t^\flat\) recovers \(t\). The remaining
right adjunction for the identity morphism is evaluated by
`Correspondence.boundedConstructibleUpperShriekAdjunction_id_homEquiv_comp`
from `WeilConjectures.TraceFormula.ContractingGraph`.
