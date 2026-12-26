# The conjugate torus of an unramified diagram

`Langlands.Endoscopy.Weighted.diagramConjugateTorus` proves
[`DiagramConjugateTorusStatement`](DiagramConjugateTorus.md).

Let \(F\) be a nonarchimedean local field of characteristic zero,
\(K=F^{\rm sep}\), \(L\) the inertia fixed field and \(\sigma\) the Frobenius
lift `diagramFrobenius F`. We are given a connected reductive \(G\) with an
integral model \(M\), a maximal torus \(t:T\to G\) with an intersected model
\(Q\), a point \(g\in\) `unramifiedUnit M`, and the hypothesis that conjugation
by \(g(\sigma g)^{-1}\) maps the image \(U\) of \(T(K)\) in \(G(K)\) onto
itself. Write \(B_K\) and \(B_L\) for base change from \(F\).

The helper lemmas are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`, in the modules
[`GaloisDensity`](DiagramConjugateTorus/GaloisDensity.md),
[`Descent`](DiagramConjugateTorus/Descent.md),
[`Automorphism`](DiagramConjugateTorus/Automorphism.md),
[`Tower`](DiagramConjugateTorus/Tower.md) and
[`Model`](DiagramConjugateTorus/Model.md). This file adds
`split_unramified`, which repeats the private lemma of that name in
[`DiagramEpsilonTorusProof`](DiagramEpsilonTorusProof.md).

## The torus

\(G\) is smooth and affine over \(F\) (`IsConnectedReductive.smooth`,
`IsConnectedReductive.isAffineHom`). `exists_conjugate_torus` gives a maximal
torus \(s:S\to G\) and \(c:B_K S\cong B_K T\) with
`GeometricLie.ConjugatesTori K s t g c`. Its proof shows first that the
hypothesis for \(\sigma\) implies the same normalizer condition for every
\(\tau\in\operatorname{Gal}(K/F)\). This holds because \(g\) comes from an
\(L\)-point, and the powers of the arithmetic Frobenius are dense in
\(\operatorname{Gal}(L/F)\) (`map_conj_eq_of_frobenius`). The conjugate of
\(B_K(t)\) by \(g^{-1}\) is then Galois invariant and descends to \(F\).

## The model

`integralModelSchematicClosure` applied to the closed subgroup \(s\) gives an
integral model \(P\) of \(S\) and a morphism of models \(e_P:P\to M\) over
\(s\) that is a closed subgroup. `IntegralModel.Hom.integralPoints_eq_comap`
and `unramifiedUnit_eq_comap` describe the integral and the unramified integral
points of \(P\) as inverse images of those of \(M\). With the reductivity below,
\(P\) is an intersected model for \(s\) in \(M\).

**Reductivity.** By definition of `unramifiedUnit M`, the point \(g\) is the
image in \(G(K)\) of \(y=\)`M.baseChangeUnramified.integralPointMap w` for an
integral section \(w\) of the unramified base change of \(M\), that is,
\(g=\)`GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)`.
`exists_iso_conj_of_tower` turns the conjugacy over \(K\) into
\(c_L:B_L S\cong B_L T\) such that \(c_L\) followed by \(B_L(t)\) and the inner
automorphism of \(y^{-1}\) is \(B_L(s)\). The intersected model \(Q\) supplies
reductivity of \(Q\) and a closed morphism of models \(Q\to M\) over \(t\).
`isReductive_of_conj` then shows that \(P\) is reductive. Over the integers of
\(L\) it identifies the base changes of \(P\) and \(Q\) through \(c_L\) and the
integral point \(w\), and it descends reductivity along
\(\mathcal O_F\to\mathcal O_L\). The reductivity of \(M\) itself is not used.

## Splitting over the inertia fixed field

`split_unramified` shows that a torus with a reductive integral model splits
over \(L\). A commutative reductive model is a relative torus
(`relativeTorus_of_commutative_reductive`). Its special fibre is a torus, and
`exists_isIso_genericSplitTorusHom_baseChangeUnramified` makes the generic
split-torus map of the unramified base change an isomorphism. It applies to
\(P\).

## The automorphism clause

Given \(\theta\in\operatorname{Aut}G\) and \(\alpha\in\operatorname{Aut}T\) with
\(t\) followed by \(\theta\) equal to \(\alpha\) followed by \(t\), and with
\(\theta(g)=g\), `exists_aut_restrict` gives \(\beta\in\operatorname{Aut}S\)
with \(s\) followed by \(\theta\) equal to \(\beta\) followed by \(s\). Over
\(K\), \(\theta\) fixes the conjugator and therefore preserves the conjugate of
\(B_K(t)\), which is \(B_K(s)\). The equality of images descends to \(F\), and
\(\beta\) is the induced isomorphism of the closed subgroup \(S\).
