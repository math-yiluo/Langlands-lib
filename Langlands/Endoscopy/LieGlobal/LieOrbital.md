# Orbital integrals on the norm-one group

For a connected reductive group \(G\) over a number field \(k\), put
\(H=G(\mathbb A_k)^1\). Write \(X_{\mathbb A}\) for the diagonal image
of a rational Lie vector \(X\). The subgroup `adelicLieStabilizer X` is
\(C=\{g\in H:\operatorname{Ad}(g)X_{\mathbb A}=X_{\mathbb A}\}\).
Let \(L\) be `principalLieStabilizer X`.

`LieOrbitalMeasures X` uses the fixed Haar measure on \(H\), counting
measure on \(L\), and one right-invariant measure on \(C\) positive on
nonempty opens and finite on compact sets. It includes compatible Borel
quotient measures \(d\dot g\) on \(C\backslash H\) and \(d\dot c\) on
\(L\backslash C\).

`LieOrbitalStatement` assumes finite Lie coordinates. It asserts that
\(C\) is closed and \(L=G(k)\cap C\) inside \(H\). If \(C\) is
commutative then such measures exist. For any such choice and any
Schwartz–Bruhat test \(f\), set \(F(g)=f(\operatorname{Ad}(g^{-1})X_{\mathbb A})\).
Suppose \(F\) is integrable on \(L\backslash H\) for `lieOrbitMeasure X`.
Then it is integrable on \(C\backslash H\) and

\[
 \int_{L\backslash H} F
 =\operatorname{toReal}\!\left(\int_{L\backslash C}1\,d\dot c\right)
   \int_{C\backslash H} F(g)\,d\dot g .
\]

Here the mass inside `toReal` is an extended nonnegative real. It is
finite whenever \(F\) has a nonzero value. The definitions `Converges`,
`integral` and `term` in `LieOrbitalMeasures` give the integrability on
\(C\backslash H\), the second integral on the right and the full right
side, respectively.

This is the single-class measure calculation following rational unfolding
of the integral in Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §10.9, p. 223. It leaves the stabilizer normalization free for
the comparison of different groups.
