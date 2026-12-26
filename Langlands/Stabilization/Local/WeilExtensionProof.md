# Gluing a local cocycle and a splitting character

`WeilExtension.extend` proves `WeilExtension.Statement`. The statement
formalizes the reduction in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.9, p. 1253: to extend the local
cocycle \(u_0\) it suffices to extend its character \(\chi_0\) on
\(E_0^*\) to a \(\mathrm{Gal}(E/F)\)-equivariant character of
\(\mathbb A_E^*/E^*\). There \(W_{E/F}\) is identified with
\((\mathbb A_E^*/E^*)\rtimes W_{E_0/F_0}\) modulo the antidiagonal
\(E_0^*\). The Lean proof does not use that presentation. It works on
the absolute Weil groups and glues along a set-theoretic section of
\(qj\). It allows general two-term coefficients, and it also proves the
converse and the uniqueness of the extension.

Let \(q:W\to\Gamma\) be the global projection, \(K=\ker q\), and
\(j:L\to W\) the local map. The unique place hypothesis gives surjectivity
of \(qj\) by `WeilLocalization.projection_onto`. The character
\(\chi\) on \(K\) is the given character \(\psi\) pulled back by
`WeilAbelianization.toClasses`. This map intertwines conjugation by
\(g\) with the action of \(q(g)\), as seen by applying the injective
idèle class inclusion and using `RelativeWeilGroup.conjugation`.

Choose a representative \((x,b)\) of the local class and a section \(s\)
of \(qj\). For \(l=s(q(g))\) put
\[
  f(g)=\chi\bigl(gj(l)^{-1}\bigr)x(l).
\]
Since \(\Gamma\) is discrete, \(g\mapsto s(q(g))\) is continuous, so
\(f\) is continuous. In fact
\(f(a j(t))=\chi(a)x(t)\) for **every** \(a\in K\), \(t\in L\).
Indeed \(z=t s(qj(t))^{-1}\) lies in the local splitting kernel and
\(a j(t)\,j(s(qj(t)))^{-1}=a\,j(z)\). Hence \(\chi(j(z))=x(z)\) and
\(x(t)=x(z)x(s(qj(t)))\).

Multiplying two such decompositions conjugates the second kernel
factor by \(j(t)\). Equivariance of \(\chi\) and the cocycle law for
\(x\) now give the cocycle law for \(f\). Since \(d\chi=1\), the same
element \(b\) satisfies the compatibility equation. Setting one of the
two factors equal to the identity recovers each prescribed restriction.
`WeilLocalization.localization_injective` gives uniqueness on classes.

Conversely, for a global representative \((f,b)\), evaluate the
cocycle law on \(ga=(gag^{-1})g\) for \(a\in K\) and cancel \(f(g)\).
This gives equivariance of the restriction. The compatibility equation
at \(a\) gives \(d(f(a))=1\). Surjectivity of \(qj\) and of `toClasses`
(by `WeilAbelianization.classes_open`) gives both assertions for
\(\psi\). Restricting along \(j\) commutes with passing to splitting
characters, giving the last condition.
