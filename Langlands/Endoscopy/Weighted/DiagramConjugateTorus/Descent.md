# Galois descent of the conjugate torus

This module constructs the torus \(S\) of
[`DiagramConjugateTorusStatement`](../DiagramConjugateTorus.md) by Galois
descent from \(K=F^{\rm sep}\). The declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`. Write \(B\) for base
change along \(F\to K\).

## Points over an extension

For a field extension \(K/F\) and a group scheme \(G\) over \(F\):

- `coeffEquiv_symm_eq_sectionOver`: the inverse of the coefficient comparison
  `baseChangeCoeffEquiv F K G` sends a point \(g\in G(K)\) to
  `GeometricLie.sectionOver K g`, the \(K\)-point of \(B(G)\) used in
  `GeometricLie.ConjugatesTori`. The proof compares underlying morphisms with
  `baseChangeCoeffEquiv_left`, `AffineWeil.sectionsCoeffEquiv_symm_left` and
  `Lie.affineBaseChangeEquiv_left`.
- `mem_range_baseChange_iff`: for \(f:T\to G\), a \(K\)-point of \(B(G)\) lies
  in the image of \(B(f)\) exactly when its coefficient point lies in the image
  of \(T(K)\to G(K)\). This uses `baseChangeCoeffEquiv_map`.
- `range_comp_innerIso_eq_of_normalizes`: let \(K\) be algebraically closed,
  \(t:T\to G\) a torus whose base change \(B(t)\) is a maximal torus, and \(n\)
  a \(K\)-point of \(B(G)\) whose coefficient point normalizes the image of
  \(T(K)\). Then \(B(t)\) followed by the inner automorphism of \(n\) has the
  same image subfunctor as \(B(t)\). Both are closed subgroups with smooth
  sources, so `SubgroupFunctor.IsRepresentedBy.eq_iff_algClosed_points_of_smooth`
  reduces the claim to \(K\)-points. There `SubgroupFunctor.basePoint_smul_range`
  and `SubgroupFunctor.mem_basePoint_smul` describe the image of the composite
  as a conjugate, and `mem_range_baseChange_iff` with `map_conj_eq_iff` (from
  [`GaloisDensity`](GaloisDensity.md)) finishes.

## The descent

`exists_conjugate_torus` takes \(F\) nonarchimedean local of characteristic
zero, a smooth affine \(G\) with an integral model \(M\), a maximal torus
\(t:T\to G\), a point \(g\in\) `unramifiedUnit M`, and the hypothesis that
conjugation by \(g(\sigma g)^{-1}\) maps the image \(U\) of \(T(K)\) onto
itself. It produces \(s:S\to G\) and \(c:B(S)\cong B(T)\) with \(s\) a maximal
torus and `GeometricLie.ConjugatesTori K s t g c`.

Let \(x\) be the \(K\)-point of \(B(G)\) corresponding to \(g\), so
\(x=\)`sectionOver K g`.

1. `maximalTorusBaseChange` makes \(B(t)\) a maximal torus, and
   `IsMaximalTorus.comp_iso` makes \(i\), the map \(B(t)\) followed by the
   inner automorphism \(\operatorname{Int}(x^{-1})\), one as well.
2. For \(\tau\in\operatorname{Gal}(K/F)\),
   `range_radicalGaloisHom_comp_innerIso_eq` reduces the Galois invariance of
   the image of \(i\) to the invariance of the image of \(B(t)\) under the inner
   automorphism of \(x\,\tau(x^{-1})\). By `baseChangeCoeffEquiv_rationalConjugate`,
   the coefficient point of \(x\,\tau(x^{-1})\) is \(g(\tau g)^{-1}\).
   `map_conj_eq_of_frobenius` shows that conjugation by it preserves \(U\).
   `range_comp_innerIso_eq_of_normalizes` then gives the invariance.
3. `Descent.GaloisInvariantClosedSubgroup.overlap_range_eq` and
   `IsMaximalTorus.exists_descent_of_overlap_range_eq` descend \(i\) to a
   maximal torus \(s:S\to G\) with an isomorphism \(e:B(S)\cong B(T)\) such that
   \(e\) followed by \(i\) is \(B(s)\).
4. With \(c=\)`commIsoOfGrpIso e`, `innerIso_inv_hom` rewrites
   \(\operatorname{Int}(x^{-1})\) as the inverse of \(\operatorname{Int}(x)\). So
   \(e\) followed by \(B(t)\) equals \(B(s)\) followed by
   \(\operatorname{Int}(x)\), which is `ConjugatesTori K s t g c`.

The descent lemma runs under `maxHeartbeats 1000000`.
