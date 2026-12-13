# Corollary II.2.4 of Kazhdan and Patterson from Theorem II.2.3

Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122,
deduce Corollary II.2.4 (continuation, singularities and residue of the finite Whittaker
coefficient \(\Psi_f\) of the Eisenstein series over a totally imaginary field) from
Theorem II.2.3. This module proves that deduction in the Library's formulation:

- `kpFiniteWhittakerContinuationProperties_of_eisensteinWhittakerContinuationProperties`: for a
  cover `D` with finite coefficient group `A`, a splitting `σ`, a character `ε` and continuous
  homomorphic sections `j` at the complex places (`hsec`: the projection of `j v g` is `g`), the
  first and third assertions of Theorem II.2.3
  (`KPEisensteinWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε`) imply
  `KPFiniteWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε j`.
- `kpFiniteWhittakerContinuation_of_eisensteinWhittakerContinuation`:
  `KPEisensteinWhittakerContinuationStatement → KPFiniteWhittakerContinuationStatement` (in the
  same universe), by the first theorem applied to the data of the corollary.

The module does not prove Theorem II.2.3 (`KPEisensteinWhittakerContinuationStatement`), so it
does not prove `KPFiniteWhittakerContinuationStatement` outright.

Generic lemmas of the module: `isMeromorphicOn_univ_of_differentiable_entire` (an entire function
is meromorphic on the whole space), `isOpen_setOf_forall_add_mem` and `dense_setOf_forall_add_mem`
(\(\{\nu : s_v + \nu \in R_v\ \forall v\}\) is open, resp. dense, for finitely many open, resp. open
dense, \(R_v\)), `isMeromorphicOn_prod_roots_affine` (the product
\(\prod_{i<j} \Lambda_{ij}(b + n(\nu_i - \nu_j))\) of meromorphic functions of one variable is
meromorphic on every open dense set where all factors are analytic),
`mem_kpComplexDominantRegion_of_mul_sub_eq`, `gammaComplex_denominator_exceptional_pos` (at
\(z = 0\), equal angular weights and \(n(t_i - t_j) = j - i\), the reciprocal Tate factor
\(\Gamma_{\mathbb C}(z + n(t_i - t_j) + |n(k_i - k_j)|/2)^{-1}\) is positive) and
`exists_isKPComplexFlatFamily_jacquetIntegral_ne_zero` (a flat family whose complex Jacquet
integral is entire and nonzero at a given point, from
`KPComplexOpenCell.exists_jacquetIntegral_ne_zero`).

## Scope of the reduction

`KPEisensteinWhittakerOnSections` and `KPFiniteWhittakerOnSections` express
these two assertions for a specified family of submodules of sections.
The first uses each submodule for convergence, meromorphy, evaluation and
the residue hypothesis. The second also takes a predicate on local
families, used to test the given complex Jacquet continuation, the extension
property of the finite section and the resulting coefficient identities.

`kpFiniteWhittakerOnSections_of_eisensteinWhittakerOnSections` proves the
implication for any such submodules contained in the inducing spaces,
provided the local predicate implies flatness and at every parameter some
allowed family has nonzero *continued* Jacquet value. In the proof below,
Jacquet factors of reference families denote these entire continuations.
For the smooth specialization the submodules are the full inducing spaces,
the predicate is flatness and the witnesses have entire Jacquet integrals
by `exists_isKPComplexFlatFamily_jacquetIntegral_ne_zero`.

For the cross ratio, the proof extends the assignment `Eis` outside the
submodule using the defining series of the canonical flat family. Uniqueness
of flat deformation gives agreement with the series on the convergence
chamber for every section. Only the two sections in the cross ratio need
meromorphic Whittaker coefficients, and both are in the submodule. This
argument makes no claim about meromorphy of the extension on other sections.

## Proof of the main theorem

Fix \(\omega, l, \chi, \Lambda\), the continuation `Eis` on \(U\), \(\psi\), the archimedean data
\(k, s\) and the continuations \(J_v\), and write \(W(\varphi)\) for the Whittaker coefficient at
\(1\), \(L^\pm(\nu) = \prod_{i<j} \Lambda_{ij}(\{1, 0\} + n(\nu_i - \nu_j))\),
\(N(\nu) = \prod_v\) `kpComplexNormalizedWhittakerFactor n (k v) (s v + ν)`, \(\pi^N\) the power
\(\pi^{|S_\infty| \cdot |\{i<j\}|}\), and \(\Gamma_d(\nu)\) the product over roots and complex places
of the reciprocal Tate factors, so that the product of the `kpFiniteRootLFunction` factors is
\(L^-(\nu)\,\Gamma_d(\nu)\).

1. **Real parts.** `IsKPEisensteinExponent.re_sub_of_infiniteComponent` gives
   \(\operatorname{Re}(s_{v,i} - s_{v,j}) = l_i - l_j\). At an exceptional \(\omega\),
   `IsKPAdelicExceptionalCharacter.eq_of_infiniteComponents` gives equal angular weights and
   \(n(s_{v,i} - s_{v,j}) = j - i\); then every \(s_v\) is dominant and \(N(0) > 0\), \(\Gamma_d(0) > 0\)
   (`kpComplexNormalizedWhittakerFactor_pos`, `gammaComplex_denominator_exceptional_pos`).
2. **The constant.** If \(\omega\) is exceptional and \(L^+\) tends to some \(a' > 0\) along the
   approach set of Theorem II.2.3, put \(a = \pi^N a' / (N(0)\,\Gamma_d(0))\), a positive real number;
   the limit \(a'\) is unique, so \(a\) does not depend on the section. Otherwise \(a = 1\).
3. **Reference section.** Choose \(\nu_s\) in the range of convergence with every \(s_v + \nu_s\)
   dominant (`exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion`), flat families
   \(F^0_v\) with entire Jacquet continuations nonzero at \(s_v + \nu_s\), and a section \(f^0\)
   factoring through \(G\) and \(F^0\). Let \(C_0(\nu) = \prod_v \mathrm{Jac}(F^0_v(s_v + \nu))\) and
   \(N = G_1 / E_2\) with \(G_1 = \prod_v (\Gamma^n_{\mathbb C})^{-1}\) and
   \(E_2 = \prod_v (L\text{-product})^{-1}\), both entire. With \(Q = G_1 C_0 E_2\), entire and
   nonzero at \(\nu_s\), put
   \[
   V = U \cap \{L^- \text{ and } L^+ \text{ factors analytic}\} \cap \{Q \neq 0\},\qquad
   \Phi(\nu) = \pi^N\, L^+(\nu)\, W(\mathrm{Eis}\ \nu\ f^0)\, \bigl(N(\nu)\, C_0(\nu)\bigr)^{-1}.
   \]
   \(V\) is open and dense, and \(\Phi\) is meromorphic on \(V\) as a product of meromorphic
   functions (`isMeromorphicOn_prod_roots_affine`, the first assertion of II.2.3,
   `isMeromorphicOn_of_eqOn_div` for \((N C_0)^{-1} = E_2/(G_1 C_0)\)).
4. **Cross ratio.** For any section \(f\) factoring through \(G\) and flat families \(F\), with entire
   continuations \(c_v\) of the Jacquet integrals (`kpComplexJacquetEntireContinuation`),
   `kpEisensteinWhittaker_mul_prod_entire_comm` gives
   \(W(\mathrm{Eis}\ \nu\ f^0)\prod_v c_v(s_v+\nu) = W(\mathrm{Eis}\ \nu\ f)\, C_0(\nu)\) on \(U\).
5. **Holomorphy near the chamber.** For \(\nu_0\) with \(l + \operatorname{Re}\nu_0\) in the closed
   positive chamber off the root hyperplanes, \(s_v + \nu_0\) is in the closed dominant region by
   step 1. Choose flat families \(F^1\) with entire Jacquet continuations nonzero at \(s_v + \nu_0\) and a
   section \(f^1\); the first assertion of II.2.3 gives a function \(h\) holomorphic near \(\nu_0\)
   with \(L^+ W(\mathrm{Eis}\ \nu\ f^1) = h\). By step 4, near \(\nu_0\) on \(V\),
   \(\Phi = \pi^N h \cdot \prod_v \Gamma^n_{\mathbb C}(s_v+\nu) \cdot E_2 \cdot C_1^{-1}\), with
   \(C_1 = \prod_v \mathrm{Jac}(F^1_v(s_v+\nu))\); this is holomorphic on a neighbourhood where
   \(\operatorname{Re}((s_v + \nu)_i - (s_v + \nu)_j) > -1/n\) and \(C_1 \neq 0\)
   (`differentiableAt_kpComplexMetaplecticGammaFactor`).
6. **Factorization.** For \(F, f\) as in step 4, the continuations \(J_v\) agree with the entire
   \(c_v\) on their domains by the identity theorem (`IsMeromorphicOn.eq_of_eqOn_isOpen`, both
   agreeing with the Jacquet integral on the dominant region). On the open dense
   \(V' = V \cap \{s_v + \nu \in \operatorname{dom} J_v\}\) the archimedean factor is
   \(N(\nu)\prod_v c_v(s_v+\nu)\), meromorphic by `isMeromorphicOn_of_eqOn_div`, and step 4 gives
   \(\Phi \cdot \text{archimedean} = \pi^N L^+ W(\mathrm{Eis}\ \nu\ f)\).
7. **Residue.** Let \(\omega\) be exceptional and \(\theta\) a residue. For each \(F, f\), the third
   assertion of II.2.3 gives \(a' > 0\) with \(L^+ \to a'\) and
   \((L^-)^{-1} L^+ W(\mathrm{Eis}\ \nu\ f) \to a' W(\theta f)\) along the approach set, which
   contains \(V\) near \(0\) (\(V\) is dense, so \(0\) is in its closure). With step 4,
   \(N(\nu) \to N(0)\) and the choice of \(a\),
   \(\Phi\,(L^-)^{-1} \prod_v c_v(s_v+\nu) \to a\,\Gamma_d(0)\, W(\theta f)\) along \(V\). Applying this
   to a reference section whose Jacquet values at \(s_v\) are nonzero shows that
   \(\Phi\,(L^-)^{-1}\) has a limit along \(V\); comparing limits and dividing by
   \(\Gamma_d \to \Gamma_d(0) \neq 0\) gives
   \(\Phi\,(L^-\Gamma_d)^{-1} \prod_v \mathrm{Jac}(F_v(s_v)) \to a\, W(\theta f)\), the residue
   clause, since \(c_v(s_v) = \mathrm{Jac}(F_v(s_v))\) for dominant \(s_v\).
