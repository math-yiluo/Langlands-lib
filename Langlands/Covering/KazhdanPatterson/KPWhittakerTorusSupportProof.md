# Support of Whittaker coefficients on the covered torus: proof

The module `Langlands.Covering.KazhdanPatterson.KPWhittakerTorusSupportProof` proves
`KPWhittakerTorusSupportStatement` as the theorem `kpWhittakerTorusSupport`.

## Statement

Let \(F\) be a nonarchimedean local field, \(n\) invertible in \(F\) with a primitive
\(n\)-th root of unity in \(F\), \(\sigma\) a central two-cocycle of
\(\mathrm{GL}_{r+1}(F)\) with values in \(\mu_n(F)\), \(D\) local splitting data for its
projection, and give the extension \(\widetilde G\) the topology `D.topology`. Let
\(\rho\) be a complex representation of \(\widetilde G\), \(x\) a smooth vector, \(\psi\)
a nontrivial unitary additive character of \(F\) and \(\ell\) a Whittaker functional in
`kpWhittakerFunctionals σ D hn ψ ρ`. Then there is \(C>0\) such that
\(\ell(\rho(h)x)=0\) whenever \(h\) projects to \(\operatorname{diag}(t_1,\ldots,t_{r+1})\)
and \(|t_i/t_{i+1}|_F>C\) for some \(i\le r\), where \(|\cdot|_F\) is the normalized
absolute value `(LocalFieldData.ofInstances F).normalizedAbs`.

## Proof

1. **A ball of stabilizing root parameters.** Smoothness gives an open subgroup \(K\)
   with \(\rho(k)x=x\) for \(k\in K\). For each simple root \(i\), the map
   \(a\mapsto u_i(a)\), where \(u_i(a)\) is `kpWhittakerSimpleRoot σ D hn i a` (the lift
   `kpTransvectionPowerLift` of the transvection at position \((i,i+1)\) with parameter
   \(a\)), is continuous (`continuous_kpWhittakerSimpleRoot`) and sends \(0\) to \(1\)
   (from the additivity `kpWhittakerSimpleRoot_add`). So the finite intersection
   \(S=\bigcap_i\{a : u_i(a)\in K\}\) is a neighbourhood of \(0\) in \(F\), and
   `LocalFieldData.exists_normalizedAbs_ball_subset` gives \(\varepsilon>0\) with
   \(\{a : |a|_F<\varepsilon\}\subseteq S\).

2. **The bound.** Since \(\psi\) is nontrivial there is \(a\in F\) with
   \(\psi(a)\ne1\); then \(a\ne0\), and the bound is \(C=|a|_F/\varepsilon>0\).

3. **Conjugation.** Let \(h\) project to \(\operatorname{diag}(t)\) with
   \(|b|_F>C\) for \(b=t_i/t_{i+1}\), and put \(y=a\,t_{i+1}/t_i\), so \(yb=a\). By
   multiplicativity of \(|\cdot|_F\), \(|y|_F|b|_F=|a|_F<\varepsilon|b|_F\), hence
   \(|y|_F<\varepsilon\) and \(u_i(y)\in K\). The lemma
   `conj_kpTransvectionPowerLift_of_diagonal` gives
   \(h\,u_i(y)\,h^{-1}=u_i(t_i\,y\,t_{i+1}^{-1})=u_i(a)\).

4. **Vanishing.** Writing \(W=\ell(\rho(h)x)\),
   \[
   W=\ell(\rho(h)\rho(u_i(y))x)=\ell(\rho(u_i(a))\rho(h)x)=\psi(a)\,W,
   \]
   using the Whittaker equivariance `mem_kpWhittakerFunctionals` and the value
   `kpWhittakerCharacter_simpleRoot` of the generic character on \(u_i(a)\). Since
   \(\psi(a)\ne1\), \(W=0\).

In the proof the bound is chosen from \(K\) and \(\psi\) alone, and the same bound serves
every simple root. The hypothesis that \(n\) is invertible in \(F\) enters only through the
definitions of the lifted root elements and the Whittaker subgroup; the hypothesis that
\(F\) contains a primitive \(n\)-th root of unity is not used.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem I.4.1(a), printed p. 85, whose proof calls part (a) a triviality from the
smoothness of the exceptional representation; and Theorem II.3.1(a), printed p. 130,
whose proof (printed p. 131) deduces part (a) from Theorem I.4.1. The argument above is
the standard one for this triviality: an open stabilizer of the vector contains small
root elements, and conjugation by the torus enlarges their parameters.
