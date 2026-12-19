# Proof of the quotient Iwasawa formula through a Levi

`Langlands.Endoscopy.Weighted.LeviIwasawaProof.leviIwasawa` proves
[`LeviIwasawaStatement`](LeviIwasawa.md). This is the integration formula
\(g = luk\) of J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.4, in quotient form. The Lean proof does not
follow a written proof from the literature. It reduces the formula to an
abstract statement about groups with a factorization \(G = j(L)\,U\,K\), and
gets the normalization constant from an integrality lemma proved over the ring
of integers.

## Notation

\(F\) is the nonarchimedean local field, \(\mathcal O\) its ring of integers and
`M` the hyperspecial integral model of \(G\). The other symbols are:

- \(\chi\) is the cocharacter of `M` and \(\lambda\) = `M.genericCocharacter χ`.
- \(L\) = `M.cellLevi χ`, and \(j\) = `rationalPoints.map (M.cellLeviHom χ)`
  is the map \(L(F) \to G(F)\).
- \(U(F)\) = `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)`, the
  rational points of \(U_G(\lambda)\).
- \(K\) = `M.integralPoints`.

The file has four steps. The last declaration assembles them.

## 1. Integrality of the two factors

`levi_unipotent_integral` proves the following. Let \(l \in L(F)\) and
\(u \in U(F)\) with \(j(l)\,u \in K\). Then \(j(l) \in K\) and \(u \in K\).

1. **\(j(l)u\) lies in the parabolic.** The range of `M.cellLeviHom χ` is the
   dynamic centralizer \(Z_G(\lambda)\) (`M.isRepresentedBy_cellLeviHom χ`).
   So \(j(l)\,u\) lies in \(P_G(\lambda)(F)\), by
   `Dynamic.centralizer_le_parabolic` and `Dynamic.unipotent_le_parabolic`.
   By `M.isRepresentedBy_cellParabolicHom χ`, it is therefore the image of a
   rational point \(w\) of `M.cellParabolic χ`.
2. **\(w\) is integral.** The Library builds an integral model of the parabolic
   ([`IntegralModel.DynamicParabolic`](../../GroupScheme/IntegralModel/DynamicParabolic.md)).
   Its inclusion into `M` has as underlying morphism the closed subgroup
   `Dynamic.Affine.parabolicHom χ`, which is \(P_M(\chi) \to M\) over
   \(\mathcal O\). This construction needs `M` smooth, which
   `IntegralModel.isSmooth_of_reductive_localField` gives from the
   hyperspecial hypotheses.
   [`IntegralModel.Hom.mem_integralPoints_of_map_mem`](../../GroupScheme/IntegralModel/DynamicCentralizer.md)
   then shows that \(w\) comes from an \(\mathcal O\)-point \(x\) of the
   parabolic model. The image \(x'\) of \(x\) in `M` is an \(\mathcal O\)-point
   of \(P_M(\chi)\). By `IntegralModel.Hom.integralPointMap_naturality`, its
   generic image is \(j(l)\,u\).
3. **Splitting over \(\mathcal O\).**
   [`Dynamic.exists_centralizer_mul_unipotent`](../../GroupScheme/Dynamic/NestedDecomposition.md)
   over \(\mathcal O\) writes \(x' = c\,d\), with \(c\) a point of
   \(Z_M(\chi)\) and \(d\) a point of \(U_M(\chi)\).
4. **Generic images.** `integralPointMap_mem_of_mem` passes from a subgroup
   functor of `M` to one of \(G\) through base change to \(F\) and the generic
   identification. With the base-change formulas
   [`Dynamic.centralizer_baseChange` and `Dynamic.unipotent_baseChange`](../../GroupScheme/Dynamic/BaseChange.md)
   and with functoriality (`Dynamic.centralizer_le_comap`,
   `Dynamic.unipotent_le_comap`), it gives `integralPointMap_mem_centralizer`
   and `integralPointMap_mem_unipotent`. So the generic images satisfy
   \(c_F \in Z_G(\lambda)(F) \cap K\) and \(d_F \in U(F) \cap K\).
5. **Uniqueness.** From \(c_F d_F = j(l)\,u\), the element
   \(c_F^{-1} j(l) = d_F u^{-1}\) lies in \(Z_G(\lambda)(F) \cap U_G(\lambda)(F)\).
   This intersection is trivial by
   [`Dynamic.eq_one_of_mem_centralizer_of_mem_unipotent`](../../GroupScheme/Dynamic/Decomposition.md),
   which applies because \(G\) is affine and hence separated. Hence
   \(j(l) = c_F \in K\) and \(u = d_F \in K\).

## 2. The Iwasawa decomposition

`levi_unipotent_integral_factor` proves \(G(F) = j(L(F))\,U(F)\,K\).
[`IntegralModel.cellIwasawa`](../../GroupScheme/IntegralModel/IwasawaCellDynamic.md)
gives \(G(F) = P(F)\,K\), with \(P(F)\) the image of the rational points of
`M.cellParabolic χ`. Over \(F\), `Dynamic.exists_centralizer_mul_unipotent`
splits a point of \(P_G(\lambda)(F)\) as \(z\,t\), with
\(z \in Z_G(\lambda)(F) = j(L(F))\) and \(t \in U(F)\).

`cellLeviHom_conj_mem_unipotent` proves that \(j(L(F))\) normalizes \(U(F)\),
using `Dynamic.conj_mem_unipotent`.

## 3. The abstract formula \(dg = dl\,du\,dk\)

`lintegral_eq_lintegral_levi_unipotent_compact` is a statement about abstract
measurable groups. Its hypotheses are:

- \(j \colon L \to G\) is a measurable homomorphism;
- \(U\) and \(K\) are subgroups of \(G\), with \(K\) measurable;
- \(j(L)\) normalizes \(U\), and \(G = j(L)\,U\,K\);
- \(dg\), \(dl\), \(du\) are left-invariant s-finite measures;
- \((dl \times du)\{(l,u) : j(l)u \in K\} = 1\).

Let \(dk\) be the restriction of \(dg\) to \(K\), written `dg.comap Subtype.val`.
Then every measurable \(f \ge 0\) satisfies
\[
\int_G f\,dg = \int_L \int_{U \times K} f(j(l)\,u\,k)\,d(du \times dk)\,dl .
\]

The proof applies
[`CompactFactorization.lintegral_restrict_lintegral_mul`](../../Analysis/Local/CompactFactorizationIntegral.md)
with \(X = L \times U\), \(\rho = dl \times du\) and \(\iota(l,u) = j(l)\,u\).
That result needs, for each \(x_0 = (l_0, u_0)\), a \(\rho\)-preserving map
\(\sigma\) with \(\iota(\sigma(x)) = \iota(x_0)^{-1}\iota(x)\). The proof
takes
\[
\sigma(l,u) = \bigl(l_0^{-1}l,\ c(l_0^{-1}l)\,u\bigr),
\qquad c(l) = j(l)^{-1} u_0^{-1} j(l) \in U .
\]
This map is a skew product of a left translation of \(L\) with left
translations of \(U\), so it preserves \(\rho\) (`MeasurePreserving.skew_product`).

The cited result gives
\(\int_K \int_X f(\iota(x)\,k)\,d\rho\,dg = \rho(\iota^{-1}K) \int_G f\,dg\),
and \(\rho(\iota^{-1}K) = 1\) by hypothesis. The formula follows by
`lintegral_subtype_comap` and Tonelli's theorem.

## 4. Descent to quotients

`lintegral_quotient_eq_of_fibre` is the quotient form of the formula. Its
hypotheses are:

- \(G\) and \(L\) are Hausdorff, locally compact and second countable, and
  \(j\) is continuous;
- \(H \le G\) and \(H_L \le L\) are closed, with \(j(H_L) \le H\);
- \(dh\) is the image of \(dh_L\), and \(\nu\), \(\nu_L\) are compatible quotient
  measures (`QuotientIntegration.IsCompatible`);
- every measurable \(f\) satisfies
  \(\int f\,dg = \int dl \int f(j(l)\,m(y))\,d\rho(y)\).

The conclusion is
\[
\int_{H\backslash G} \Phi\,d\nu =
\int_{H_L\backslash L} \int \Phi(H\,j(p_{\mathrm{out}})\,m(y))\,d\rho(y)\,d\nu_L(p).
\]

The proof uses results of
[`QuotientNormalizingFunction`](../../Analysis/Local/QuotientNormalizingFunction.md).

1. `exists_continuous_isNormalizingFunction` gives a continuous
   \(\rho_G \colon G \to [0,\infty)\) with \(\int_H \rho_G(hg)\,dh = 1\) for
   every \(g\).
2. `IsCompatible.lintegral_eq_lintegral_mul_comp` gives
   \(\int \Phi\,d\nu = \int_G \Phi(Hg)\,\rho_G(g)\,dg\).
3. The hypothesis expands this integral over \(L\) and \(\rho\).
4. The Weil formula for \((dl, dh_L, \nu_L\)) rewrites the result as an integral
   over \(H_L\backslash L\) of the \(H_L\)-average
   (`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`,
   `quotientAverageENNReal_mk`).
5. At \(l = p_{\mathrm{out}}\), the function \(\Phi(H\,\cdot)\) is invariant
   under \(j(H_L)\). Tonelli's theorem then reduces the average to
   \(\int \Phi(H\,j(l)\,m(y)) \int_{H_L} \rho_G(j(h)\,j(l)\,m(y))\,dh_L\,d\rho\).
6. The inner integral equals \(\int_H \rho_G(h\,\cdot)\,dh = 1\), because
   \(dh\) is the image of \(dh_L\) (`lintegral_map`).

## 5. Assembly

`leviIwasawa` first sets up the topological and measure-theoretic facts:

- \(G(F)\) and \(L(F)\) are Hausdorff, locally compact and second countable
  (`rationalPoint_t2Space`, `rationalPoint_locallyCompactSpace`,
  `rationalPoint_secondCountableTopology`).
- \(j\) is continuous (`continuous_rationalPointMap`).
- \(U(F)\) is closed, hence locally compact. This is
  `isClosed_rationalPoint_subgroup` applied to the closed subgroup
  `Dynamic.Affine.unipotentHom` that represents \(U_G(\lambda)\).
- \(K\) is open (`isOpen_integralPoints_localField`), so measurable, and \(dk\)
  is finite because \(dg(K) = 1\).

**Volume.** By step 1,
\(\{(l,u) : j(l)u \in K\} = j^{-1}(K) \times (U(F) \cap K)\). Its
\(dl \times du\)-measure is therefore
\(dl(j^{-1}K)\cdot du(U(F)\cap K) = 1\).

**\(H_L\) is closed.** `M.cellLeviHom χ` is a closed immersion
(`M.cellLeviHom_closed χ`), so \(j\) is injective by
[`isClosedEmbedding_rationalPointMap`](../../AlgebraicGeometry/PointTopology/RepresentedSubgroup.md).
Since \(H = j(H_L)\), it follows that \(H_L = j^{-1}(H)\), which is closed.

**Conclusion.** Step 4 is applied with \(\rho = du \times dk\) and
\(m(u,k) = uk\). Its hypothesis is step 3, with steps 1 and 2 supplying the
factorization, the normalization and the volume. A last application of
`lintegral_prod` splits the integral over \(U(F) \times K\) into the iterated
integral \(\int du \int dk\) of the statement.
