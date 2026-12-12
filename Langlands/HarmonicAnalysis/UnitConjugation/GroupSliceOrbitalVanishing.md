# Orbital vanishing for a group slice with open projected image

Let \(U\) be a conjugation-invariant clopen subset of a topological ring \(B\).
For \(x\in U\) with unit centralizer \(T\), `sliceOrbitalPoint` sends \(Tg\) to
\(g^{-1}xg\) in \(U\). This is well defined because left multiplication by an
element of \(T\) leaves the conjugate unchanged.

Suppose \(H\) maps to a topological group \(E\) by \(j\) and to \(B^\times\)
by a continuous open homomorphism \(p\) of normal image \(\Gamma\). A product
test on \(E\times U\) determines a test on \(U\) by integration in its first
coordinate. If the values of an ambient test at \(g^{-1}\gamma g\) are
obtained by integrating the product test at \((g^{-1}j(h),p(h)^{-1}xp(h))\)
over \(H\), the theorem transfers orbital vanishing at \(\gamma\) to the
\(\Gamma\)-orbital distribution at \(x\) applied to the slice test extended by
zero. The hypotheses include compatible quotient measures, agreement of the
pushed-forward stabilizer Haar measures, and absolute convergence of the
downstairs orbital integrals.

This comparison implements the transfer of orbital vanishing in the semisimple
descent of Li, *La formule des traces pour les revêtements de groupes réductifs
connexes. II. Analyse harmonique locale* (2012), §4.2, Lemma 4.2.5. It combines
`SchwartzBruhat.principalOrbitIntegral_eq` with
`exists_pos_map_subgroupOrbitQuotientMap`. The quotient map from
\((p^{-1}T)\backslash H\) to \(T\backslash B^\times\) pushes its measure
forward to a positive multiple of the downstairs measure restricted to the
orbit of \(\Gamma\). The extension by zero agrees with the slice test at all
points of that orbit. The same measure identity gives the integrability
needed for principal fiber integration and identifies the resulting integral
with the positive scalar times the downstairs subgroup orbital integral.
