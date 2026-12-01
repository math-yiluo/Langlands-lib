# The slice criterion for automorphic forms on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\)

The module `Langlands.Global.AdelicParabolicSliceAutomorphyStatement` states one proposition,
`ParabolicSliceAutomorphyCriterionStatement`. It proves nothing. The proposition is the "if"
direction of the criterion of Mœglin–Waldspurger I.2.17. A function on
\(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) is automorphic as soon as it is continuous,
\(K\)-finite, and all its normalized slices on \(M_J\) are automorphic forms on
\(M_J(F)\backslash M_J(\mathbb A)\). Mœglin–Waldspurger assume smoothness where the proposition
assumes only continuity and right invariance under an open subgroup of \(G(\mathbb A_f)\).

The module `Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyReduction` uses the
proposition as a premise.

## Data

- A number field \(F\) and a group scheme \(G\) over \(F\) whose structure morphism is affine
  and locally of finite type and whose total space is affine.
- A standard parabolic family `fam` of \(G\) and a standard index \(J\), with standard
  parabolic \(P_J=M_JU_J\): Levi subgroup \(M_J\) (`fam.M J`, embedded by `fam.l J ≫ fam.p J`)
  and unipotent radical \(U_J\) (`fam.U J`, embedded by `fam.iU J ≫ fam.p J`).
- A subgroup \(K\) of \(G(\mathbb A)\) with the Iwasawa property for the minimal standard
  parabolic `fam.indexOfSimpleRoots ∅` (`IsIwasawaCompact`). \(K\) is a maximal compact
  subgroup of \(G(\mathbb A)\) (`IsMaximalCompactSubgroup`), and its inverse image in
  \(M_{L'}(\mathbb A)\) is a maximal compact subgroup for every standard index \(L'\). These are
  the hypotheses on \(K\) of `RelativeEisensteinHolomorphyAutomorphyStatement`.
- A matrix representation `rho` of \(G\) that is a closed embedding (`IsClosedSubgroup rho`), and
  smoothness `hsmooth` of \(G\) of some relative dimension. Together they define automorphic
  functions on \(G\).
- A function \(f\colon G(\mathbb A)\to\mathbb C\).

Write \(K_\infty\) for the inverse image of \(K\) in \(G(\mathbb A_\infty)\)
(`K.comap (ofInfinite F G).toMonoidHom`). For \(k\in K\), the normalized slice of \(f\) at \(k\)
is the function
\[
  f_k(m)=\delta_{P_J}(m)^{-1/2}\,f(mk),\qquad m\in M_J(\mathbb A),
\]
(`fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k`), where \(\delta_{P_J}^{-1/2}\) is the
power of the modulus character given by `parameterPower` at `-halfModulusParameter`.

## Hypotheses

1. \(f\) is left invariant under \(U_J(\mathbb A)M_J(F)\)
   (`IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) f`);
2. \(f\) is continuous;
3. \(f\) is right invariant under an open subgroup of \(G(\mathbb A_f)\);
4. the right translates of \(f\) by \(K_\infty\) span a finite-dimensional space
   (`IsInfiniteSubgroupFiniteFunction`);
5. for every \(k\in K\), \(f_k\) is automorphic on \(M_J(F)\backslash M_J(\mathbb A)\)
   (`IsAutomorphicFunctionOn`). Here the infinite compact subgroup is the inverse image of \(K\)
   in \(M_J(\mathbb A)\), pulled back further to \(M_J(\mathbb A_\infty)\), the matrix
   representation is the restriction of `rho` to \(M_J\), and the smoothness of \(M_J\) is
   `fam.leviSmooth J`.

## Conclusion

\(f\) is automorphic on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) for \(K_\infty\) and `rho`
(`fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J f`). This means: left
invariant under \(U_J(\mathbb A)M_J(F)\), smooth (`IsAdelicSmoothFunction`: continuous, smooth
along \(G(\mathbb A_\infty)\), and right invariant under an open subgroup of
\(G(\mathbb A_f)\)), \(K_\infty\)-finite, finite under the centre of the enveloping algebra, and
of moderate growth.

## Relation to the source

Mœglin–Waldspurger (I.2.17, pp. 37–38) call a function \(\phi\) on
\(U(\mathbb A)M(F)\backslash G(\mathbb A)\) automorphic if it has moderate growth and is smooth,
\(K\)-finite and \(\mathfrak z\)-finite. For \(k\in K\) they define
\(\phi_k(m)=m^{-\rho_P}\phi(mk)\) on \(M(F)\backslash M(\mathbb A)\), where \(\rho_P\) is the
half-sum of the roots of \(M\) in \(\operatorname{Lie}U\), so that
\(m^{-\rho_P}=\delta_P(m)^{-1/2}\). They state: "\(\phi\) is automorphic if and only if it is
smooth, \(K\)-finite and for all \(k\in K\), \(\phi_k\) is automorphic over
\(M(F)\backslash M\)". The proposition is the "if" direction for the standard parabolic \(P_J\).
It differs from the source in the following ways.

- *Smoothness.* In Mœglin–Waldspurger (I.2.5, p. 26) a function is smooth if near every point
  it is locally constant in the finite-adelic variable and infinitely differentiable in the
  archimedean variable; with \(K\)-finiteness, a smooth function is right invariant under an
  open compact subgroup of \(G(\mathbb A_f)\). The Library's `IsAdelicSmoothFunction` asks for
  continuity, smoothness along \(G(\mathbb A_\infty)\) and right invariance under an open
  subgroup of \(G(\mathbb A_f)\). The proposition assumes only continuity and right invariance
  under an open subgroup of \(G(\mathbb A_f)\). This is a weaker hypothesis, and it still
  implies smoothness. The \(K_\infty\)-translates of \(f\) span a finite-dimensional space \(V\) on which
  \(K_\infty\) acts by right translation; by continuity of \(f\) this representation is
  continuous, so its matrix coefficients are smooth functions on the compact Lie group
  \(K_\infty\). Then \(f(umk)=\delta_{P_J}(m)^{1/2}\sum_i c_i(k)\,f_{k_i}(m)\) for finitely many
  \(k_i\) and smooth coefficients \(c_i\). The slices are smooth, and the multiplication map
  \(U_J\times M_J\times K_\infty\to G\) at the archimedean places is a surjective submersion.
  So \(f\) is smooth along \(G(\mathbb A_\infty)\).
- *\(K\)-finiteness.* For \(K=K_\infty K_f\), finiteness under \(K\) is finiteness under
  \(K_\infty\) together with right invariance under an open subgroup of \(K_f\). The
  proposition states these as hypotheses 3 and 4.
- *The compact subgroup.* Mœglin–Waldspurger fix \(K\) in good position with respect to a
  minimal Levi subgroup (I.1.4). The proposition allows any \(K\) with the stated Iwasawa and
  maximality properties. The argument below uses only the Iwasawa decomposition
  \(G(\mathbb A)=P_J(\mathbb A)K\).

## Mathematical content

The following explains why the proposition holds. It is explanatory and not proved here.

Every \(g\in G(\mathbb A)\) is \(umk\) with \(u\in U_J(\mathbb A)\), \(m\in M_J(\mathbb A)\),
\(k\in K\), and then \(f(g)=\delta_{P_J}(m)^{1/2}f_k(m)\). Smoothness follows as above. By
hypotheses 3 and 4 the slices \(f_k\), \(k\in K\), lie in a finite-dimensional space spanned by
finitely many of them. For \(\mathfrak z\)-finiteness, Mœglin–Waldspurger use the Harish-Chandra
homomorphism \(\mathfrak z\to\mathfrak z_M\): an ideal of finite codimension of
\(\mathfrak z_M\) kills all slices, and its inverse image in \(\mathfrak z\) kills \(f\). Moderate
growth follows from that of the finitely many spanning slices: \(\delta_{P_J}(m)\) and the height
of the Levi component \(m\) of \(g\) are bounded by powers of the height of \(g\), because \(K\)
is compact, the Levi projection \(P_J\to M_J\) is a morphism of affine varieties, and characters
are bounded by powers of the height (compare Mœglin–Waldspurger I.2.2 (ii) and (v)).

**Why continuity is assumed.** Without it the proposition is false. Take \(G=SL_2\) over
\(\mathbb Q\), \(P_J\) the Borel subgroup of upper triangular matrices,
\(K=SO(2)\times\prod_pSL_2(\mathbb Z_p)\), and a discontinuous homomorphism
\(\chi\colon SO(2)\to\mathbb C^\times\) that is trivial on \(\{\pm1\}=SO(2)\cap P_J(\mathbb R)\);
it exists because \(SO(2)\cong\mathbb R/\mathbb Z\) is a divisible group with a quotient
\(\mathbb R/\mathbb Q\) that is a \(\mathbb Q\)-vector space. Put \(f(pk)=\chi(k_\infty)\) for
\(p\in P_J(\mathbb A)\) and \(k\in K\). Then \(f\) is left \(P_J(\mathbb A)\)-invariant, right
invariant under \(\prod_pSL_2(\mathbb Z_p)\), its \(K_\infty\)-translates span the line
\(\mathbb Cf\), and every slice \(f_k=\chi(k_\infty)\,\delta_{P_J}^{-1/2}\) is an automorphic
function on \(M_J(\mathbb Q)\backslash M_J(\mathbb A)\). But \(f\) is not continuous, so it is
not automorphic.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.17 (pp. 37–38): automorphic forms on
  \(U(\mathbb A)M(k)\backslash G\), and the criterion that such a function is automorphic if and
  only if it is smooth, \(K\)-finite and all its slices \(\phi_k\) on \(M\) are automorphic.
  I.2.5 (p. 26): smooth functions. I.2.2 (pp. 20–21): properties of heights. I.1.4: the maximal compact
  subgroup in good position.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
