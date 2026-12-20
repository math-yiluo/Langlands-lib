# Multiplicativity of normalized Weyl operators at a fixed parameter

`Langlands.Endoscopy.GenericIntertwining.normalizedProduct` proves
[`NormalizedProductStatement.{u, v}`](NormalizedProductStatement.md).
It formalizes the operator calculation in Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §A.6, pp. 151–152, proof of Proposition 1.7.2.
At a fixed parameter the inputs are multiplicativity of `R`, compatibility
of `R` and `R'` with conjugation by `a`, and the left cocycle of Lemma A.6.1.

## Proof

Write \(Q_2=\tilde a^{-1}E\tilde a\), \(Q_3=\tilde w^{-1}F\tilde w\) and
\(Q'_3=\tilde b^{-1}F\tilde b\) for `a.pullback`, `w.pullback` and
`b.pullback`. The transports `a.transports_pullback` and
`p.transports_pullback` carry \(Q_2\) to \(E\) and \(Q_3\) to \(Q'_3\),
respectively. Specializing the conjugation hypothesis to these transports
gives `hc`, the identity
\[
 L(\tilde a)\circ R_{Q_3\mid Q_2}
 = R'_{Q'_3\mid E}\circ L(\tilde a).
\]
Here each left translation has scalar \(1\). For either transport `t`, the
local lemma `hleft` uses the definition of `Lift.Transports.left` and
`one_smul` to express `t.left π κ₁ x` as `κ₁ • t.left π 1 x`.

Unfolding the normalized operators exposes \(R_{Q_3\mid D}\).
Multiplicativity factors it through \(Q_2\), and the cocycle rewrites the
left translation by \(\tilde w\). Thus the operator for `w` becomes
\[
 C\circ \kappa_2 L(\tilde b)\circ \kappa_1 L(\tilde a)
  \circ R_{Q_3\mid Q_2}\circ R_{Q_2\mid D},
 \qquad C=\texttt{F.map (p.cast π)}.
\]
The map \(C\) identifies the target induced from \(b(a\pi)\) with the one
induced from \(w\pi\).

By `Representation.IntertwiningMap.ext` and `LinearMap.ext`, it suffices
to compare values on a section \(f\). The proof evaluates `hc` at
\(R_{Q_2\mid D}f\) to obtain `hc'`. It uses `hleft` to extract
\(\kappa_1\), applies `hc'`, and uses `map_smul` and `hleft` in reverse to
move the scalar inside \(R'_{Q'_3\mid E}\). The resulting value is
\[
 C\bigl(\kappa_2 L(\tilde b)\, R'_{Q'_3\mid E}
   (\kappa_1 L(\tilde a)\, R_{Q_2\mid D}f)\bigr),
\]
which is the required composite on \(f\). No scalar is cancelled, so the
argument also covers zero normalization factors.
