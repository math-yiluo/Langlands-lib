# Descent of a product integration formula with a central factor

This module passes a product decomposition of a Haar measure on a group \(G\) to the left quotient \(H\backslash G\) by a closed subgroup \(H\). The decomposition has a factor that lies in \(H\) and commutes with the other factors. The setting is that of a Levi reduction of orbital integrals. There \(G\) has a decomposition \(G=MANK\) with \(M\) a reductive group, \(A\) central in \(MA\) and \(H=TA\) a Cartan subgroup with \(T\le M\). The quotient \(H\backslash G\) is then parametrized by \(T\backslash M\times NK\).

The module `QuotientFactorizationProduct` proves a related descent, `QuotientFactorizationProduct.IsCompatible.map_quotientFactorizationProduct`, in the case where \(j\) restricts to an isomorphism \(J\cong H\) carrying \(\mu_J\) to \(\mu_H\). Here \(H\) need not be the image of \(J\). It is the image of \(J\times Y\) under \((s,y)\mapsto j(s)a(y)\), and commutativity moves the factor \(a(y)\) past \(j(m)\).

## Setting

- \(G\) and \(M\) are Hausdorff, locally compact, second countable topological groups with Borel measurable structures, and \(H\le G\), \(J\le M\) are closed subgroups.
- \(j:M\to G\) is a continuous homomorphism with \(j(J)\subseteq H\) (hypothesis `hjJ`).
- \(k:X\to G\) and \(a:Y\to G\) are continuous maps from second countable spaces with Borel structures. The values of \(a\) lie in \(H\) and commute with every \(j(m)\).
- \(\mu_G\), \(\mu_M\), \(\mu_H\), \(\mu_J\) are measures, finite on compact sets, with \(\mu_H\) and \(\mu_J\) right invariant. The quotient measures \(\nu_G\) on \(H\backslash G\) and \(\nu_M\) on \(J\backslash M\) are compatible with them in the sense of `IsCompatible`. Both quotients carry left quotient spaces `LeftQuotient` with their Borel structures.
- \(\rho_Y\) on \(Y\) and \(\rho\) on \(X\) are s-finite.

## Results

- `quotientSubgroupProductMap H J j hjJ k`: the map
\[
\Psi:J\backslash M\times X\to H\backslash G,\qquad (Jm,x)\mapsto H\,j(m)\,k(x),
\]
well defined because \(j(J)\subseteq H\). The lemma `quotientSubgroupProductMap_mk` evaluates it on representatives, and `continuous_quotientSubgroupProductMap` shows that it is continuous when \(j\) and \(k\) are.
- `IsCompatible.map_quotientSubgroupProduct`: suppose that
\[
(s,y)\mapsto j(s)\,a(y)\ \text{ carries } \mu_J\otimes\rho_Y \text{ to } c'\mu_H
\]
(as a map \(J\times Y\to H\)) and that
\[
(m,y,x)\mapsto j(m)\,a(y)\,k(x)\ \text{ carries } \mu_M\otimes(\rho_Y\otimes\rho) \text{ to } c\,\mu_G,
\]
for constants \(c,c'\in[0,\infty]\). Suppose also that a normalizing function \(r\) for \((H,\mu_H)\) is given (`IsNormalizingFunction`). Then
\[
c'\,\Psi_*(\nu_M\otimes\rho)=c\,\nu_G .
\]
The normalizing function only serves the proof, and `exists_continuous_isNormalizingFunction` provides one.

## Proof

It suffices to compare the integrals of a measurable \(f:H\backslash G\to[0,\infty]\). Put \(F(g)=f(Hg)\,r(g)\). Then
\[
\int_G F\,d\mu_G=\int_{H\backslash G}f\,d\nu_G,
\]
by the Weil formula for the compatible triple (`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`): the inner average over \(H\) is \(f(Hg)\int_H r(sg)\,d\mu_H(s)=f(Hg)\).

By the second hypothesis, \(\int_G F\,d(c\,\mu_G)\) equals \(\int F(j(m)a(y)k(x))\) over \(\mu_M\otimes\rho_Y\otimes\rho\). Tonelli's theorem puts the integral over \(x\) outside. For fixed \(x\), the Weil formula for \(J\le M\) writes the integral over \(m\) as an integral over \(J\backslash M\) of the average over \(s\in J\) at \(sm\). Since \(a(y)\) commutes with \(j(m)\),
\[
j(sm)\,a(y)\,k(x)=\bigl(j(s)a(y)\bigr)\,j(m)k(x),
\]
with \(j(s)a(y)\in H\). So for \(b=j(m)k(x)\) the integrand is \(f(Hb)\,r(j(s)a(y)\,b)\). By the first hypothesis, the integral over \((s,y)\) is \(c'f(Hb)\int_H r(hb)\,d\mu_H(h)=c'f(Hb)=c'f(\Psi(Jm,x))\). Integrating over \(J\backslash M\) and \(X\) gives \(c'\int f\,d\Psi_*(\nu_M\otimes\rho)\). Comparing the two computations and applying the result to indicator functions gives the equality of measures.
