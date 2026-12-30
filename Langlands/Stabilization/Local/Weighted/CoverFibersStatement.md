# Double classes in a central covering

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.3.1, pp. 343–345, define \(c_T\) before the lemma on p. 344 and
split a finite average over \(U'\) and \(U''\) in its proof on p. 345.
`CoverFibersLaws` gives the corresponding identity at a point of the
quotient. It uses the chart and the convention on representatives in
`CoverTestsStatement`.

Let \(H=q(G^\flat(F))=Z(F)q(G^\star(F))\) be the full image, assumed
normal, and let \(U\) represent \(H\backslash G(F)\). The argument works
for any subgroup \(T\) containing \(Z(F)\). In the application \(T\) is
the group of points of the centralizing torus. Inversion identifies the
double classes \(H\backslash G(F)/T\) with \((TH)\backslash G(F)\).
`doubleCount` is the cardinality of the latter quotient, proved positive.

For \(u\in G(F)\), `sheet` is the image \(E_u\) of
\(x\mapsto Tq(x)u\) in \(T\backslash G(F)\). It is clopen and contains
\(Tg\) precisely when \(THu=THg\). The finite character identity is
\[
 c_T\sum_{\substack{u\in U\\Tg\in E_u}}\omega(u)
 =|U|\begin{cases}
 \omega(g)&\text{if }\omega|_T=1,\\
 0&\text{otherwise}.
 \end{cases}
\]
The character is trivial on \(H\) by the chart hypothesis. This formula
keeps the multiplicities of coinciding images and incorporates the
vanishing of the inner average \(d\) on p. 345. It concerns only the
finite sum and the topology of the pieces. Transport of the quotient
measures is a separate step.
