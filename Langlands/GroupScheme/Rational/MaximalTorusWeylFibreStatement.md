# Rational conjugacy in one realized Weyl cocycle fibre

`Langlands.GroupScheme.MaximalTorusWeylFibreStatement.{u}` is a reduction to
the descent of cohomologous transporters and the finiteness of first
cohomology of a single torus.

Let \(K\) be an algebraic closure of a characteristic-zero field \(F\), both
in `Type u`, and let \(G/F\) be connected reductive. Fix two maximal torus
embeddings \(i:T\to G\) and \(j_0:S_0\to G\) over \(F\). A point
\(h\in G(K)\) and an isomorphism \(e_0:T_K\simeq (S_0)_K\) are given with
\(\operatorname{Int}(h)\circ i_K=(j_0)_K\circ e_0\).
For \(\sigma\in\operatorname{Aut}(K/F)\) put
\[
 c_h(\sigma)=h^{-1}\sigma(h),\qquad
 w_h(\sigma)=[c_h(\sigma)]\in N_G(T)(K)/Z_G(T)(K).
\]
The latter is `torusTransporterWeylCocycle` in `relativeWeylGroup` for
\(i_K\). Since the maximal torus is self-centralizing, the denominator is
\(T(K)\) in its given embedding.

The two inputs are `MaximalTorusTransporterDescentStatement.{u}` and
`HasFiniteGaloisH1 F K S₀.toGrp`. The first includes rational conjugacy of
the targets of transporters cohomologous in the source normalizer. The
second supplies finitely many \(S_0(K)\)-valued cocycles representing all
classes for the action `rationalConjugate` on the given \(F\)-torus.
Here cocycles satisfy \(c(\sigma\tau)=c(\sigma)\sigma(c(\tau))\) and are
trivial on the fixing subgroup of some finite intermediate field.

The conclusion gives a finite family of maximal \(F\)-torus embeddings
\(j_a:S_a\to G\), indexed by `Fin n`. For any other maximal torus embedding
\(k:U\to G\) over \(F\) and transporter \((g,e)\) from \(i_K\) to \(k_K\),
pointwise equality \(w_g(\sigma)=w_h(\sigma)\) for every \(\sigma\) implies
`SubgroupConjugate k (j a)` for some \(a\). This means conjugacy by a point
of \(G(F)\) together with an isomorphism \(U\simeq S_a\) over \(F\). The
family may have repetitions. The equality is imposed on the projected
functions themselves, before taking any cohomology classes.

## Origin and scope

David Renard, *Représentations des groupes réductifs p-adiques*, 9 July
2026, V.2.1, printed p. 104 (PDF p. 110), recalls finiteness of rational
conjugacy classes of maximal tori in characteristic zero over a
nonarchimedean local field. The source ID is
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

The single-fibre reduction is internal. It arises by changing the source
of the transporters to \(S_0\) using \(h^{-1}\) and lifting their Galois
differences through \(j_0\). This explains why the cohomology of this
actual torus suffices and why no local-field structure is needed once
cohomology finiteness is given. The assertion concerns a realized fibre
and makes no claim about the number of different projected functions.
