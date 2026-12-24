# Exact realization over a decomposition field

`Langlands.Stabilization.Local.ExactCompletion.Statement` gives the
finite-place field construction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1249–1250. Fix a number field \(F\), an algebraic closure
\(\Omega\), a finite place \(p\), a finite Galois field \(E/F\)
inside \(\Omega\), and a finite Galois extension \(S/F_p\).

There is a finite Galois enlargement \(N/F\) of \(E\) inside
\(\Omega\) with the following property for every \(w\mid p\) of \(N\).
Take the decomposition field \(K\) of \(w\) in \(N/F\). There is a
place \(t\) of \(K\) above \(p\) with \(w\) the unique place of \(N\)
above \(t\), an \(F_p\)-isomorphism \(b:K_t\simeq F_p\), and an
\(F_p\)-embedding \(\iota:S\to N_w\).

There is a number field \(L\) in the tower \(K\to L\to N\), Galois
over \(K\), with a unique place \(q\) above \(t\) and \(w\mid q\).
Its degree over \(K\) equals \([S:F_p]\). Its image in \(N\) consists
exactly of those \(x\) whose image in \(N_w\) belongs to \(\iota(S)\).
There are isomorphisms
\[
 e:L_q\simeq S,\qquad
 \pi:\operatorname{Gal}(L/K)\simeq\operatorname{Gal}(S/F_p).
\]
The first restricts to \(b\) on \(K_t\). On \(x\in L\), the composite
\(\iota e\) agrees with the map through \(N\), and
\(\pi(g)e(x)=e(gx)\) for every \(g\in\operatorname{Gal}(L/K)\).

In X.9 one starts with a splitting field for the torus in the role of
\(E\). The fields \(N,K,L,S\) correspond respectively to \(E'\), the
new base \(F\), the intermediate field denoted there by \(E\), and
\(E_0\). The condition on membership expresses the choice of the fixed
field of the subgroup fixing \(E_0\), since after the change of base
the decomposition group is the entire Galois group. The statement
supplies the field comparison used before comparing torus actions.
