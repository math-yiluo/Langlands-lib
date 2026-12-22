# Comparing restricted logarithmic pairings

This is a criterion for the comparison across tori in the pairing of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
I.6.3(13). It concerns the common group model of `TorusLogCup`. It
requires common geometric and dual cycles before restriction, as well
as the norm conditions below.

Let \(j,i:\Gamma\to H\) be homomorphisms, related by
\(i(g)=\rho(w_g)j(g)\) with \(w\) a cocycle for an action on a Coxeter
group \(K\). Assume \(\rho(K)\) acts trivially on the coefficients and
\(j\) induces the given action of \(\Gamma\). Then \(i\) also induces
this action, so both cups take values in the same coefficient module.
Restriction precomposes actions and cochains, leaving points, periods
and their evaluations unchanged. The restricted complexes accept all
cochains, as this comparison uses abstract group cohomology.

For any logarithm upstairs, `cup_pull` identifies evaluation on the
restricted logarithm with pullback of the two-cocycle. The only change
in the logarithmic defects uses preservation of products under the
homomorphism. `value_eq` thus converts a coboundary for the quotient
of pullbacks into equality of pairings for any one character of
\(H^2(\Gamma,M)\).

`comparison` assumes that the reference action permutes the simple
reflections compatibly with conjugation in \(H\). At each simple
reflection the geometric representative must admit `ReflectionNorm`
after a change by a boundary. By `norm_coboundary` the quotient of
the pullbacks is then a coboundary. Choosing logarithms by surjectivity
and applying `value_eq` proves equality.
