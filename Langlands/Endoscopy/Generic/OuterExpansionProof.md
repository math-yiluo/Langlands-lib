# Preservation of the regular coefficients under averaging

`Langlands.Endoscopy.Generic.outerExpansion` proves
`OuterExpansionStatement`, the averaging calculation that accompanies
AGIKMS, Remark 1.6.2(3), pp. 22–23, in the regular coefficient argument
of §D.3 (pp. 183–188). The proof uses only the definitions of
`averagedExpansion`, `Tempered.outerAverage` and `Tempered.Expands`,
the linearity of each character distribution, and ring arithmetic.

## The averaged expansion

Write \(\Theta_a\) for the character distribution of \(\pi_a\), \(F\) for
the Fourier transform of \(A\), \(R_r\) and \(D_b\) for its regular and
lower orbital distributions, \(\rho_n\) for its radius and \(g_b\) for its
gaps, and \(f^c=f\circ c^{-1}\) for the pullback of a group test along
\(c^{-1}\).

`averagedExpansion` keeps the radius and the gaps, so the first two
conditions of `Expands`, \(\rho_n\to 0\) and \(g_b>0\), are those of the
hypothesis on \(A\).

For the third condition fix an index \(a\) and a test \(x\). Intersect three
eventual sets in `atTop`: the set where the chart is equivariant at \(x\),
\(A_n(\tau x)=A_n(x)^c\) (the first part of `OuterCompatible`), and the sets
where the expansion of \(A\) holds at \(x\) and at \(\tau x\). For \(n\) in
the intersection, unfold the averaged chart and use the linearity of
\(\Theta_a\):
\[
 \Theta_a\bigl(\tfrac12(A_n(x)+A_n(x)^c)\bigr)
 =\tfrac12\bigl(\Theta_a(A_n(x))+\Theta_a(A_n(\tau x))\bigr).
\]
Substitute the two expansions and rewrite \(F(\tau x)=\tau(Fx)\) by the
second part of `OuterCompatible`. The third part, \(R_r(\tau y)=R_r(y)\),
makes the regular sums at \(x\) and \(\tau x\) equal, to \(S=\sum_r
c_{a,r}R_r(Fx)\). Writing \(L\) and \(L'\) for the lower sums at \(x\) and
\(\tau x\), the identity
\(\tfrac12\bigl(S+L+(S+L')\bigr)=S+\tfrac12(L+L')\) reduces the claim to
\[
 \tfrac12\Bigl(\sum_b \rho_n^{g_b}d_{a,b}D_b(Fx)
   +\sum_b \rho_n^{g_b}d_{a,b}D_b(\tau Fx)\Bigr)
 =\sum_b \rho_n^{g_b}d_{a,b}\,\tfrac12\bigl(D_b(Fx)+D_b(\tau Fx)\bigr),
\]
where \(d_{a,b}\) are the lower coefficients. The two sums are combined
into one and multiplied termwise by \(\tfrac12\); each term is then an
identity in \(\mathbb C\) closed by `ring`. The right side is the lower sum of
`averagedExpansion`, whose regular distributions and all coefficients are
those of \(A\).

## Idempotence for an involution

If \(c\) is involutive then \(c^{-1}(c^{-1}y)=y\) for every \(y\), which
follows from injectivity of \(c\). Evaluating at points, the double
pullback is the identity: \((f^c)^c=f\). Since the pullback is linear,
\[
 \text{outerAverage}\,c\,(\text{outerAverage}\,c\,f)
 =\tfrac12\Bigl(\tfrac12(f+f^c)+\tfrac12(f^c+f)\Bigr)
 =\tfrac12(f+f^c),
\]
and the last equality is closed by the `module` tactic after commuting
the summands.
