# Automorphisms preserving the conjugate torus

This module proves the automorphism clause of
[`DiagramConjugateTorusStatement`](../DiagramConjugateTorus.md). The
declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`. Write \(B\) for base
change along a field extension \(F\to K\).

`IsClosedSubgroup.comp_iso`: a closed subgroup \(i:A\to G\) followed by an
isomorphism \(G\cong C\) is a closed subgroup. The isomorphism is a closed
immersion (`IsClosedSubgroup.of_iso`), and closed immersions compose.

`exists_aut_restrict` takes closed subgroups \(s:S\to G\) and \(t:T\to G\) of
commutative group schemes, a point \(g\in G(K)\), and an isomorphism
\(c:B(S)\cong B(T)\) with `GeometricLie.ConjugatesTori K s t g c`. Let
\(\theta\in\operatorname{Aut}G\) and \(\alpha\in\operatorname{Aut}T\) satisfy
\(t\gg\theta=\alpha\gg t\) (composition in diagrammatic order) and
\(\theta(g)=g\). The lemma gives \(\beta\in\operatorname{Aut}S\) with
\(s\gg\theta=\beta\gg s\). Here \(K\) is any field extension of \(F\); the
proof uses that \(F\to K\) is fpqc (`fieldExtension_fpqc`).

The proof:

1. Let \(x\) be the \(K\)-point of \(B(G)\) corresponding to \(g\)
   (`coeffEquiv_symm_eq_sectionOver` identifies it with `sectionOver K g`).
   Since \(\theta(g)=g\), `baseChangeCoeffEquiv_map` shows that \(B(\theta)\)
   fixes \(x\), and hence \(x^{-1}\).
2. The conjugacy hypothesis gives
   \(B(s)=c\gg B(t)\gg\operatorname{Int}(x^{-1})\) (`innerIso_inv_hom`).
3. `innerIso_hom_comp` moves \(B(\theta)\) past \(\operatorname{Int}(x^{-1})\),
   which it fixes. With \(t\gg\theta=\alpha\gg t\) this gives
   \(B(s\gg\theta)=(c\gg B(\alpha)\gg c^{-1})\gg B(s)\). Hence
   \(B(s\gg\theta)\) and \(B(s)\) have the same image subfunctor
   (`SubgroupFunctor.range_iso_comp`).
4. `SubgroupFunctor.range_baseChangeHom` and
   `SubgroupFunctor.range_eq_of_baseChange_eq` descend the equality of images
   along the fpqc map \(F\to K\). Both \(s\gg\theta\) and \(s\) are closed
   subgroups, so `IsClosedSubgroup.sourceIsoOfRangeEq` gives the isomorphism
   \(\beta:S\cong S\) with \(\beta\gg s=s\gg\theta\)
   (`IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp`).
