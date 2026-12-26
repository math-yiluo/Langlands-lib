# Proof of compact character extension

`CompactExtension.extend` proves `CompactExtension.Statement`, including
the compact subgroup case used in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.9, p. 1253. The proof uses
finite-dimensional translation spaces and completeness of a separating
group of characters.

First, a continuous multiplicative function \(f:G\to\mathbb C\) with
\(f(1)=1\) has modulus one on a compact group. At a maximizer \(b\) of
\(|f|\), the inequality \(|f(gb)|\leq |f(b)|\) gives \(|f(g)|\leq 1\).
Applying this also to the inverse gives equality.

For \(g\ne 1\), write \(L_g u(t)=u(g^{-1}t)\). The density theorem
`Archimedean.dense_finiteWeights_of_haar` gives a continuous function
\(u\) with finite-dimensional translation span and \(u(1)\ne u(g)\):
the inequality defines an open subset of \(C(G,\mathbb C)\), and
Urysohn's lemma for the points \(1\) and \(g\) shows that it is
nonempty. Hence \((L_g-1)u\ne 0\). Since \(G\) is abelian, \(L_g-1\) intertwines
translations. The span of translates of this difference is the image
under \(L_g-1\) of the span of translates of \(u\).

This image contains no nonzero \(L_g\)-fixed vector. For if
\(v=L_g w-w\) is fixed, then \(L_{g^n}w=nv+w\) and
\(n\|v\|_\infty\leq 2\|w\|_\infty\) for every natural number \(n\).
Now `LieKolchin.exists_common_eigenvector` gives a nonzero \(v\) in
the image with \(L_a v=c(a)v\) for every \(a\). Thus \(c(g)\ne 1\).
Multiplicativity follows from the representation law. Evaluating at
any \(t\) with \(v(t)\ne 0\) expresses \(c(a)\) as
\(v(a^{-1}t)/v(t)\), so \(c\) is continuous. This proves
`CompactExtension.separates`: continuous circle-valued characters of a
compact Hausdorff abelian group separate every nonidentity element from
the identity.

For \(i:H\to G\) the subgroup of characters pulled back from \(G\)
is trivial on \(\ker i\) and separates points of \(H/\ker i\) by the
preceding argument. This quotient is compact Hausdorff.
`CompactQuotientCharacters.mem_of_separates_quotient` shows that the
subgroup contains every circle-valued character trivial on \(\ker i\).
Viewing the given complex character as circle-valued and the resulting
extension as complex-valued proves sufficiency. Necessity follows by
evaluation on the kernel.
