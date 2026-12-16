# Rational descent of cohomologous maximal-torus transporters

`Langlands.GroupScheme.maximalTorusTransporterDescent` proves
[`MaximalTorusTransporterDescentStatement`](MaximalTorusTransporterDescentStatement.md).
Let \(K\) be an algebraic closure of a characteristic-zero field \(F\).
For maximal tori \(i:T\to G\) and \(j:S\to G\) in a connected reductive
\(F\)-group, the first projection gives a transporter over \(K\).
The second projection compares any two transporters from \(i_K\).

## Obtaining a transporter

Smoothness and affineness of \(G\) persist under base change, and
`connectedSpace_baseChange_of_smooth_affine` gives connectedness of \(G_K\).
Apply [`maximalTorusBaseChange`](../Torus/MaximalBaseChangeProof.md) to both
embeddings. Over the algebraically closed field \(K\),
[`maximalTorusConjugacy`](../Absolute/MaximalTorusConjugacyProof.md) now gives
\(g\in G_K(K)\) and an isomorphism of commutative group schemes
\(e:T_K\simeq S_K\) with \(\operatorname{Int}(g)i_K=j_K e\).
This applies the conjugacy theorem of James S. Milne, *Algebraic Groups*
(2017), Theorem 17.10, printed p. 354 (PDF p. 370), after preservation of
maximality as in Theorem 17.82, printed p. 379 (PDF p. 395).

## Descending the conjugator

The descent argument in `TorusTransporter.exists_conjugacy_of_cohomologous`
works for any Galois field extension \(K/F\), any affine \(G\), and closed
target embeddings \(j:S\to G\) and \(j':S'\to G\). It uses the given
transporters \((g,e)\) and \((h,e')\) and a normalizer point \(n\).
For each \(\sigma\in\operatorname{Gal}(K/F)\) the assumed relation gives
\[
  \sigma(h)=h n^{-1}g^{-1}\sigma(g)\sigma(n).
\]
Consequently \(x=h n^{-1}g^{-1}\) satisfies
\[
  \sigma(x)=h n^{-1}g^{-1}\sigma(g)\sigma(n)
             \sigma(n)^{-1}\sigma(g)^{-1}=x.
\]
`TorusTransporter.fixed_of_cohomologous` proves this cancellation for
any group automorphism.

`TorusTransporter.exists_rationalExtend_of_fixed` transfers fixedness
through `baseChangeCoeffEquiv` to a condition on the coefficients of \(x\).
By [`GaloisPoint.mem_range_extend_iff_algebraic`](../AlgebraicGaloisPointDescent.md)
the coefficient point comes from \(F\). Applying the inverse of
`rationalCoeffEquiv` produces \(a\in G(F)\) with \(a_K=x\).
This works also for infinite Galois extensions. In the main theorem,
characteristic zero ensures that the chosen algebraic closure is Galois.

## Descending the domain isomorphism

Membership of \(n\) in `normalizerPoints` supplies \(v:T_K\simeq T_K\)
with \(\operatorname{Int}(n)i_K=i_Kv\). Inverting and composing the
conjugacies using `StarActionIndependence.IsConjugatingPoint.inv` and
`.mul` gives
\[
  \operatorname{Int}(a_K)j_K
  =\operatorname{Int}(h)\operatorname{Int}(n^{-1})
     \operatorname{Int}(g^{-1})j_K
  =j'_K\, e' v^{-1} e^{-1}.
\]
Here `CommGroupScheme.groupIso` views \(e' v^{-1}e^{-1}\) as an
isomorphism of group schemes. The map \(\operatorname{Spec} K\to
\operatorname{Spec} F\) is faithfully flat and quasi-compact. Since
\(j,j'\) are monomorphisms, [`subgroupConjugacyIsoOfBaseChange`](SubgroupConjugacyDescent.md)
descends the equality of represented subgroup functors and constructs
\(d:S\simeq S'\) over \(F\) with \(\operatorname{Int}(a)j=j'd\).
Thus \(a,d\) witness `SubgroupConjugate j j'` for the original embeddings.
The helper theorem also retains the formula for \(a_K\).

For cohomology by \(t\in T_K(K)\), `TorusTransporter.point_mem_normalizer`
places \(i_K(t)\) in the normalizer because the image subgroup normalizes
itself. `rationalConjugate_naturality` identifies
\(\sigma(i_K(t))\) with \(i_K(\sigma(t))\). This gives the direct
specialization `TorusTransporter.subgroupConjugate_of_torus_cohomologous`.
