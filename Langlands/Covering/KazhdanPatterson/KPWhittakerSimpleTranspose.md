# The transpose of a convergent simple intertwiner

Let \(I\) be a convergent simple intertwiner from a principal series character \(P\)
of the cover of \(\mathrm{GL}_{r+1}(F)\) to its twist by a simple transposition
\(s_i\) (`HasKPIntertwiningIntegral`). Let \(I^\sharp\) =
`kpWhittakerTranspose hn ψ I μ` be its transpose on Jacquet functionals. This file
evaluates \(I^\sharp\) at the evaluation `(P.weylTwist hg).torusEvaluation b` at a
torus coordinate \(b\). This is the rank-one matrix entry that Kazhdan and Patterson
compute in Lemma I.3.3 of *Metaplectic forms* (Section I.3, printed pp. 77–78, proof
on pp. 81–83).

`kpSimpleShellIntegral hn P ψ i hg μF b v k` is the shell integral
\[
\int_{\operatorname{ord} t=k}\psi(t^{-1})\Phi(t)\,d\mu_F(t)
\]
over the shell `ordShell k`, with \(\Phi\) the shell function
`kpSimpleShellFunction hn P i hg b v` of the module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellSum`. Kazhdan and Patterson
split the rank-one integral of Lemma I.3.3 by the absolute value of the root
coordinate in the same way.

`kpWhittakerTranspose_simple_torusEvaluation`: for every \(v\) there is a compact
open subgroup \(B\) of the Whittaker subgroup such that, for every compact open
\(K'\supseteq B\), \(I^\sharp(\mathrm{ev}_b)(v)\) is the cutoff integral
`kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b K' v`. The theorem
`exists_kpSimpleWhittakerMatrix` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleMatrix`) gives a functional
\(M\) on the torus representation of \(P\) such that, for every \(f\) in the
principal series of \(P\), the open-orbit Jacquet functional of \(M\) at \(f\)
equals that of \(\mathrm{ev}_b\) at \(I f\). The same theorem expresses \(M(v)\)
through the cutoff integral. The functional \(M\)
is \(I^\sharp(\mathrm{ev}_b)\) by the uniqueness statement
`kpWhittakerTranspose_eq_of_forall`. The test subgroup on which the Whittaker
character is trivial comes from `kpWhittakerSubgroup_compactOpenBasis`.

`kpWhittakerTranspose_simple_torusEvaluation_eq_shellSum` assumes the hypotheses of
`kpSimpleWhittakerCutoffIntegral_eq_shellSum` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellSum`):

- \(|n|=1\);
- \(\psi\) is trivial on the valuation ring and nontrivial on some element of
  order at least \(-1\);
- the root power character \(\chi\) at \((i+1,i)\) is trivial on the units of
  absolute value one, and \(\|\chi(\pi^{-1})\|<1\) for some \(\pi\) of order one.

Under them,
\[
I^\sharp(\mathrm{ev}_b)(v)=\int_{\operatorname{ord} t=1}\psi(t^{-1})\Phi(t)\,dt
+\bigl(1-\chi(\pi^{-1})\bigr)^{-1}\sum_{j=0}^{n-1}
\int_{\operatorname{ord} t=-j}\psi(t^{-1})\Phi(t)\,dt ,
\]
that is, `kpSimpleShellIntegral` at \(k=1\) plus \((1-\chi(\pi^{-1}))^{-1}\) times the
sum of `kpSimpleShellIntegral` over \(k=0,-1,\dots,-(n-1)\). The proof enlarges \(B\) to a
compact open subgroup \(K'\) that also contains the root elements \(u(a)\) with
\(\operatorname{ord} a\ge -1\). Their set is compact, being the image of a lattice
under the continuous map `kpWhittakerSimpleRoot` (`continuous_kpWhittakerSimpleRoot`),
and `kpWhittakerSubgroup_compactContainment` supplies \(K'\). The proof then applies
the shell-sum theorem to \(K'\).
