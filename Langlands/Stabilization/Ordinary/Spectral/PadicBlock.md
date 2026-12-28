# Spectral inversion through weighted descent at a p-adic place

This conditional reduction concerns Arthur, *A stable trace formula I*,
§6, the inversion after (6.4)–(6.5), pp. 84–85, and the spectral versions
and Local Theorem 2(a), p. 88. It uses the transport of triangular
expansions from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.1.5–6, pp. 945–950, and the comparison of
X.4.4–5, pp. 1191–1196, in the form proved in `PadicInvariant`.

## Matching and the Levi matrices

Fix the block of inducing characters and local transfer rows of
`PadicInversion`. For a value vector \(v\), `Rows.Matches` requires a
single inducing test with traces \(v\) and a target class matching its
regular orbital integrals, on which the designated stable form has value
\(z\). If the regular rows determine the target quotient, `matches_iff`
identifies this with \(\Delta_t v=z\). One direction uses determination to
identify the target class with the transfer. The converse interpolates the
traces and uses the given matched transfer.

`PadicBlock` uses a common finite Levi system with a vector of leading
weighted values and the ordinary recursion on orbital classes. Write
\(J_g,I_g\) for these values and their invariantization. For one local
row \(t\), `Change` gives matrices of test maps \(q\) and class maps \(T\)
to a scalar comparison \(K\). It requires compatibility with the compact
maps and a match for \(J_g(f)\) with \(\sum_l J^K_l(q_{gl}f)\). Applying
`CompactSystem.compactThetaTransport` to the recursion on both sides gives
\[
 \Delta_t I_g(x)=\sum_l I^K_l(T_{gl}x).
\]
This is `Change.transport`. The matrices can mix Levi indices.

## Recovering one label

`Evaluation` specializes the class maps at the ambient test to zero on
proper components and to the included compact input on the top component.
`Evaluation.value` is the endoscopic sum for that input. Under the regular
geometric identities, descent and lower-rank identifications of
`PadicInvariant.on_test`, this sum equals the remaining scalar invariant
term. Thus `Evaluation.transformed` gives the full row \(\Delta_t I_G(x)\).
`endoscopic_eq` sums these endoscopic values with any finite coefficients
inverting the unweighted tests. `Rows.recover` identifies the result with
\(I_G(x)_a\). Only indices in the inverse's support need evaluations.
`exists_uniform` chooses coefficients from detection of the single label
\(a\) on inducing tests. The same coefficients work for every ambient
class and every supplied family of evaluations.

These statements require the comparison data, including matching of the
leading forms. They do not produce the inducing parameters, identify the
input linear maps with specific weighted traces, or prove existence of the
matrices or evaluations for a general group.
