# Inverse reciprocity and the restriction of the twisted cocycle

`PadicSplitting.split` proves `PadicSplitting.Statement`. This is the
p-adic restriction argument of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.9, pp. 1252–1253.

Let \(q:W_F\to\operatorname{Gal}(K/F)\) be the finite Galois quotient.
Transport `character x` from \(\ker q\) to \(W_K\) using
`finiteGaloisQuotientKernelEquiv`. The lemma `descend` factors this
continuous homomorphism through the topological abelianization by
`abelianizationLift`. Composing with the inverse of the reciprocity
equivalence and with inversion gives \(\chi\) on \(K^\times\). Thus
`character x` is \(\chi\) composed with `finiteGaloisKernelReciprocity`.

The private lemma `conjugacy` works with a representative cocycle
\((f,b)\) of the class, with cocycle law
\(f(xy)=f(x)\cdot q(x)f(y)\) and compatibility
\(q(x)\cdot b=b\,d(f(x))\) (`law` and `compat` of
`WeilLocalization.Cocycle`). For \(s\in W_F\) and \(k\in\ker q\),
apply the cocycle law to the two expressions for
\(sk=(sks^{-1})s\). Cancellation gives \(f(sks^{-1})=q(s)f(k)\), where
\(q(s)\) acts on the first torus. Compatibility at \(k\), where
\(q(k)=1\), gives \(d(f(k))=1\). The surjectivity of both \(q\) and
kernel reciprocity, together with
`finiteGaloisKernelReciprocity_conjugateKernel`, transfers these facts
to \(\chi\).

Now `PadicNorm.realize` supplies \(E/K\), \(\phi\) and an unramified
character \(\rho\) of \(K^\times\) such that \(\chi=\phi\circ\rho\)
on the norms from \(E\). Given \(E\hookrightarrow L\) over \(K\),
transitivity of field norms (`norm_mem`) puts every norm from \(L\)
in this subgroup.

To construct \(\eta\) on \(L^\times\), `unramified` pulls the Weil
character associated to \(\rho\) back along \(W_L\to W_K\) and applies
`descend` again. A unit of \(L\) lifts under inverse reciprocity to an
element of degree zero, whose image in \(W_K\) still has degree zero
by `localDegree_extensionWeilMap`. Hence \(\eta\) is trivial on units.
Finally `reciprocityUnits_extensionWeilMap` identifies restriction
with the field norm, giving the claimed formula for the class.
