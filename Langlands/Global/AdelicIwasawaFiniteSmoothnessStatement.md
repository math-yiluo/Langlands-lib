# Smoothness of \(K_\infty\)-finite functions that are smooth along an Iwasawa subgroup

The module `Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement` states one proposition,
`IwasawaFiniteSmoothnessStatement.{u}`. It proves nothing. The proposition says that a
continuous function on \(G(\mathbb A)\) that has finite level and is finite under \(K_\infty\)
is smooth in the sense of Mœglin–Waldspurger I.2.5 as soon as it is smooth along
\(P(\mathbb A_\infty)\) after every right translation by \(K\), where \(P(\mathbb A)K=G(\mathbb A)\).
It is the archimedean ingredient of the slice criterion for automorphy
(Mœglin–Waldspurger I.2.17): the module
`Langlands.Global.AdelicParabolicSliceAutomorphyReduction` derives
`ParabolicSliceAutomorphyCriterionStatement` from it.

## Data

- A number field \(F\) (in the universe `u`) and a group scheme \(G\) over \(F\) with affine total
  space whose structure morphism is locally of finite type and smooth of some relative dimension
  \(d\) (`SmoothOfRelativeDimension d G.X.hom`).
- A group scheme \(P\) over \(F\) with affine total space and a homomorphism `p : P ⟶ G` that is a
  closed immersion. No parabolicity is required.
- A subgroup \(K\) of \(G(\mathbb A)\) that is compact with \(p(P(\mathbb A))\,K=G(\mathbb A)\)
  (`IsIwasawaCompact p K`) and maximal among compact subgroups of \(G(\mathbb A)\)
  (`IsMaximalCompactSubgroup F G K`).
- A function \(f\colon G(\mathbb A)\to\mathbb C\).

Write \(K_\infty\) for the inverse image of \(K\) in \(G(\mathbb A_\infty)\)
(`K.comap (ofInfinite F G).toMonoidHom`). For \(a\in P(\mathbb A_\infty)\) and
\(b\in P(\mathbb A_f)\), \((a,b)\) is the point of \(P(\mathbb A)\) with these components
(`pair`).

## Hypotheses

1. \(f\) is continuous;
2. some open subgroup \(L\) of \(G(\mathbb A_f)\) fixes \(f\) under right translation:
   \(f(gl)=f(g)\) for \(l\in L\);
3. the right translates of \(f\) by \(K_\infty\) span a finite-dimensional space
   (`IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) f`);
4. for every \(k\in K\) and every \(b\in P(\mathbb A_f)\), the function
   \(a\mapsto f(p(a,b)\,k)\) on \(P(\mathbb A_\infty)\) is plot-smooth
   (`functionInfiniteSlice F P (fun q => f (map F P G p q * k)) b ∈ InfinitePlotSmoothFunctions F P`).

## Conclusion

\(f\) is smooth (`IsAdelicSmoothFunction F G f`): continuous, every infinite slice
\(x\mapsto f(x,b)\) with \(b\in G(\mathbb A_f)\) is plot-smooth on \(G(\mathbb A_\infty)\), and \(f\)
is right invariant under an open subgroup of \(G(\mathbb A_f)\). Only the second clause is new;
the other two are hypotheses 1 and 2.

Plot-smoothness of a function on \(G(\mathbb A_\infty)\) (`IsPlotSmooth`, module
`Langlands.GroupScheme.AffinePointSmoothFunctions`) means smoothness after composition with every
coordinate-smooth family of points. For smooth \(G\) it is ordinary smoothness on the real
manifold \(G(\mathbb A_\infty)\) (`isPlotSmooth_iff_contMDiff`, module
`Langlands.Automorphic.GroupSchemeManifoldSmooth`).

## Relation to the sources

The proposition is derived; it is not stated in the sources. Mœglin–Waldspurger (I.2.5, p. 26)
call a function on \(G(\mathbb A)\) smooth if near every point it is locally constant in the
finite-adelic variable and infinitely differentiable in the archimedean variable. In I.2.17
(pp. 37–38) they characterise automorphic forms on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) as the
smooth, \(K\)-finite functions whose slices \(m\mapsto m^{-\rho_P}\phi(mk)\) are automorphic on
\(M\); smoothness is a hypothesis there. In the Library's version of the criterion
(`ParabolicSliceAutomorphyCriterionStatement`), smoothness is replaced by continuity and finite
level. The proposition supplies the missing smoothness: by \(\phi(umk)=m^{\rho_P}\phi_k(m)\), the
slices give smoothness along \(P(\mathbb A_\infty)\) after translation by \(k\), which is
hypothesis 4. The proposition isolates the analytic step and states it for an arbitrary closed
subgroup \(P\) with \(P(\mathbb A)K=G(\mathbb A)\), since parabolicity plays no role in it.

## Why the proposition holds

The following explains why the proposition is true. It is not proved in this module.

- *The compact group is a product.* \(G(\mathbb A)=G(\mathbb A_\infty)\times G(\mathbb A_f)\),
  and the product of the two projections of \(K\) is a compact subgroup containing \(K\), so
  maximality gives \(K=K_\infty\times K_f\). From \(P(\mathbb A)K=G(\mathbb A)\) one gets
  \(G(\mathbb A_\infty)=P(\mathbb A_\infty)K_\infty\) and
  \(G(\mathbb A_f)=P(\mathbb A_f)K_f\).
- *The archimedean multiplication is a submersion.* \(G_\infty=G(\mathbb A_\infty)\) is a real
  Lie group, and \(P_\infty=P(\mathbb A_\infty)\) and the compact subgroup \(K_\infty\) are closed
  Lie subgroups (over a field of characteristic \(0\) the group scheme \(P\) of finite type is
  smooth). The differential of \(\mu(q,k)=qk\) at \((q,k)\) sends \((qX,Yk)\) to \(q(X+Y)k\), so
  its rank is \(\dim(\mathfrak p+\mathfrak k)\) everywhere. Since \(\mu\) is surjective, Sard's
  theorem forces this rank to be \(\dim G_\infty\). So \(\mu\) is a surjective submersion and has
  smooth local sections.
- *Smooth matrix coefficients.* By hypothesis 3 the right translates of any right translate
  \(h=f(\,\cdot\,k_f)\), \(k_f\in K_f\), by \(K_\infty\) span a finite-dimensional space \(V\). By
  continuity of \(f\), \(K_\infty\) acts continuously on \(V\). A continuous finite-dimensional
  representation of a compact Lie group is smooth. So, for a basis
  \(h(\,\cdot\,k_1),\dots,h(\,\cdot\,k_n)\) of \(V\) with \(k_i\in K_\infty\), the coefficients in
  \(h(gk)=\sum_i c_i(k)\,h(gk_i)\) are smooth functions on \(K_\infty\).
- *Conclusion.* Let \(b\in G(\mathbb A_f)\) and write \(b=q_fk_f\) with \(q_f\in P(\mathbb A_f)\)
  and \(k_f\in K_f\). For \(q\in P_\infty\) and \(k\in K_\infty\),
  \[
    f(qk\,b)=f\bigl(p(q,q_f)\,k\,k_f\bigr)=\sum_i c_i(k)\,f\bigl(p(q,q_f)\,k_ik_f\bigr),
  \]
  and each \(q\mapsto f(p(q,q_f)\,k_ik_f)\) is smooth by hypothesis 4. So
  \((q,k)\mapsto f(\mu(q,k)\,b)\) is smooth on \(P_\infty\times K_\infty\). Composing with smooth
  local sections of \(\mu\) shows that \(x\mapsto f(xb)\) is smooth on \(G_\infty\).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.5 (p. 26): smooth functions on \(G(\mathbb A)\). I.2.17
  (pp. 37–38): automorphic forms on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) and the slice
  criterion. [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
