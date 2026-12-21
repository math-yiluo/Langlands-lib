# Stable conjugacy across a central quotient

Kottwitz, *Rational conjugacy classes in reductive groups*
(`kottwitz-1982-rational-conjugacy-classes`), §3, pp. 788–789, Lemma 3.1,
relates stable conjugacy to lifting along a $z$-extension. The comparison
below fixes both rational lifts and makes the action of the kernel explicit.
It addresses the algebraic part of the fibre calculation after (2.11) in
Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), p. 27. Boundedness outside $S$ is a
separate restriction.

Let $q:G\to Q$ be a central quotient of connected reductive groups over a
characteristic-zero field $F$, with kernel an induced torus $i:Z\to G$.
For $x,y\in G(F)$, `stableTranslations i hG x y` is the set of $z\in Z(F)$
such that $x$ and $i(z)y$ satisfy the `StableConjugate` test. The stable
class interpretation concerns semisimple elements. If $C_G(x)$ is connected
reductive, `stableTranslations_self` identifies the set for $y=x$ with the
geometric class stabilizer in $Z(F)$. The proof uses the equivalence of
coefficient points and sections after base change to $\bar F$ to compare the
two conjugacy tests.

`CentralQuotient.stableTranslations_nonempty_iff` assumes
`RationalComponentRatioStatement`, using only its first conclusion

$$q^{-1}(C_Q(qx)^\circ)=C_G(x)^\circ.$$

Then the translation set is nonempty exactly when $qx,qy$ satisfy the test
in $Q$. Indeed `discrepancy_iff` evaluates the displayed equality on geometric
points. Projection takes a transporter upstairs to one downstairs because
$q i(z)=1$. Conversely lift a geometric transporter of $qx$ to $qy$ to
$g\in G(\bar F)$ by induced-torus surjectivity. The discrepancy
$g\sigma(g)^{-1}$ belongs to $C_G(x)^\circ(\bar F)$, so it commutes with
$x$. Multiplying out shows that $g^{-1}xg$ is fixed by $\sigma$. By Galois
descent it is rational, and by exactness it is $i(z)y$ for a unique rational
$z$ for this choice of $g$.

Finally `CentralQuotient.zExtension_stable_iff` also assumes
`SemisimpleCentralizerStatement`. For a $z$-extension and semisimple $x$ the
full centralizer upstairs is then connected reductive. Thus the test on
$qx,qy$ amounts to **geometric** conjugacy of $x$ and $i(z)y$ for some
**rational** $z$. This last distinction accounts for the Galois condition
in the stable relation downstairs.
