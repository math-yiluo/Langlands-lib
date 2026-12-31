# Fixed cosets and the two component factors

This criterion compares the component factors in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2,
p. 789, and VII.5.8, pp. 828–830. It uses the passage between the
parameter identities in VII.3.3–4, pp. 790–791, and the root tests
of VII.1.7 (3), p. 765.

Write \(Z\) for the full centralizer of the chosen rational point and
\(H\subset Z(\bar F)\) for the image of its identity component on
geometric points. `DescentNeutral.Test` is the following implication
for every \(g\in Z(\bar F)\).
\[
  \bigl(\forall\sigma\in\Gamma_F,\;g^{-1}\sigma(g)\in H\bigr)
  \ \Longrightarrow\ g\in H.
\]
The first part of `DescentNeutralStatement` says this is equivalent to
the order \(m\) of `Input.FixedXi` being one. Connectedness of the full
centralizer is sufficient. The test allows a disconnected centralizer
whose only fixed component is the identity component.

The second part is a conditional normalization comparison. The Library
distribution `descended` uses the positive factor \(m\) with the
Tamagawa ratio \(\tau(G)/\tau(G_\epsilon)\) in the model's coordinates.
`DescentReciprocal.value` multiplies this distribution by \(m^{-2}\),
retaining the same representative, linear maps and support tests.
Assume that `SA` agrees with this latter value at all good inner
parameters and that `AE` agrees with the invariant distribution at good
nonexceptional parameters. The comparison also takes the reciprocal
calculation, inner exclusion, omitted-place root comparison, inclusion
of good places and parameter descent as named premises, with the local
norm charts for the supplied outside changes.

With these hypotheses VII.3.2 in the positive convention holds exactly
when the displayed test holds on the good support of `descended`.
VII.3.3 is equivalent to VII.3.2 under the same hypotheses. In
particular both follow if the full centralizers on this support are
connected. This gives a sufficient geometric condition without imposing
connectedness at parameters with zero auxiliary distribution. It leaves
the two distribution comparisons and the general disconnected case open.
