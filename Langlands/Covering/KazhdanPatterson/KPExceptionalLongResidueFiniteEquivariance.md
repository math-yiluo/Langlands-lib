# Right equivariance of the exceptional long residue under finite adelic translations

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
§II.1, p. 114) define the normalized long intertwining operator
\(\tilde I_{w_0}(f,\omega)=\lim_{\omega'\to\omega}
(\prod_{\alpha>0}L((\omega')_\alpha^{\,n}))^{-1}I_{w_0}(f,\omega')\) and
factor it into local operators. That it commutes with right translations is
implicit there. The module
`KPExceptionalLongResidueFiniteEquivariance` proves this for right
translation by every element \(h\) of the cover whose image in
\(\mathrm{GL}_r(\mathbb A_K)\) has trivial archimedean component. It works
with the data of `KPExceptionalLongResidueLocalFactorizationProperties`. The
module `KPExceptionalLongResidueCompactEquivariance` treats elements over the
standard maximal compact subgroup. There the height character is right
invariant, whereas here it changes under the translation.

## Height increments

For \(a, g\in\mathrm{GL}_r(\mathbb A_K)\), `iwasawaHeightIncrement a g` is
the vector
\[
\delta_a(g)_j=\log\lVert t_j(ga)\rVert-\log\lVert t_j(g)\rVert,
\qquad j=1,\dots,r,
\]
of increments of the logarithmic Iwasawa norms (`iwasawaNorm`).

- `iwasawaHeightIncrement_mul_left`: \(\delta_a(bg)=\delta_a(g)\) for upper
  triangular \(b\), by `iwasawaHeightShift_mul_left`.
- `iwasawaHeightIncrement_mul_right`: \(\delta_a(gk)=\delta_a(g)\) when
  \(k\) and \(a^{-1}ka\) lie in the standard maximal compact subgroup. Write
  \(gka=ga\cdot(a^{-1}ka)\); the Iwasawa norms are right invariant under
  that subgroup (`iwasawaNorm_mul_of_mem_standardCompact`).
- `finite_range_iwasawaHeightIncrement`: if \(a\) has trivial archimedean
  component, \(\delta_a\) takes finitely many values. By the Iwasawa
  decomposition (`exists_isStandardIwasawaFactorization`) and left
  invariance, every value is a value on the standard compact subgroup
  \(K_{\mathrm{std}}\). On \(K_{\mathrm{std}}\) the function is locally
  constant. For \(k\) near \(k_0\), the finite component of
  \(a^{-1}k_0^{-1}ka\) lies in the open subgroup of integral finite
  matrices. Its archimedean component is that of \(k_0^{-1}k\). Hence
  \(k_0^{-1}k\) and its conjugate lie in \(K_{\mathrm{std}}\), and right
  invariance applies. A locally constant function on a compact space has
  finite range.
- `borelIwasawaHeightCharacter_mul_right`:
  \(e^{\langle\nu,H(ga)\rangle}
  =e^{\sum_i\delta_a(g)_i\nu_i}\,e^{\langle\nu,H(g)\rangle}\) for the Iwasawa
  height character `borelIwasawaHeightCharacter`. This follows from its
  definition as an exponential of a sum of logarithmic norms.

## General lemmas

- `exists_contDiff_interpolation`: for a finite set \(T\subset\mathbb R^r\)
  and a point \(s\) there is a smooth \(\chi:\mathbb R^r\to\mathbb C\) with
  \(\chi(s)=1\) and \(\chi(s')=0\) for \(s'\in T\), \(s'\ne s\). It is
  \(\prod_{s'\in T\setminus\{s\}}\lVert v-s'\rVert^2/\lVert s-s'\rVert^2\)
  with the Euclidean norm, written as a sum of squares of coordinates.
- `isMeromorphicOn_differentiable_mul`: an entire scalar function times a
  meromorphic function is meromorphic with the same domain of holomorphy.
  Multiply the local presentation of the second factor by the first.
- `borelIntertwiningIntegral_finset_sum`: if the intertwining integrands of
  finitely many functions are integrable, the intertwining integral of a
  linear combination is the linear combination of the integrals. This is
  `integral_finsetSum` and `integral_const_mul`.

## The equivariance

`kpLongResidue_rightTranslation_of_infinite_eq_one` assumes the following.
\(A\) is finite, \(\mu\) is a covolume-one Haar measure, \(\omega\) is a
Kazhdan–Patterson Eisenstein character, and \(l\) is a Kazhdan–Patterson
Eisenstein exponent. Whenever \(l+\operatorname{Re}\nu-\rho\) lies in the
open dominant Weyl chamber, \(\rho\) the half-sum of the positive roots
(equivalently, every adjacent difference of \(l+\operatorname{Re}\nu\) is
strictly greater than \(1\): `IsKPEisensteinDominant`, the range of
absolute convergence in Kazhdan–Patterson §II.1, pp. 108–109; call this the
convergence chamber), the long intertwining integral of the flat family through \(f\in\mathcal
F_0(\omega)\), evaluated at \(g\), equals the height character of the
reversed parameter at an Iwasawa diagonal of \(p(g)\) times \(Iw\,\nu\,f\,g\).
Each \(\nu\mapsto Iw\,\nu\,f\,g\) is meromorphic with domain of holomorphy
\(V\). The residue filter is nontrivial, and \(\tilde I\) is a limit of
\(Iw\) at \(0\) normalized as the residues (`IsKPExceptionalResidue`). The
theorem concludes \(\tilde I(R(h)f)=R(h)(\tilde I f)\) for every
\(f\in\mathcal F_0(\omega)\) and every \(h\) whose image \(a=p(h)\) has
trivial archimedean component.

Proof. Let \(T\) be the finite set of values of \(\delta_a\). For
\(s\in T\) let \(\chi_s\) be the interpolating function above. Put
\(f_s(x)=\chi_s(\delta_a(p(x)))\,f(xh)\).

1. Each \(f_s\) lies in \(\mathcal F_0(\omega)\). Indeed \(R(h)f\) does
   (`rightTranslation_mem_kpEisensteinSections`). Multiplying a section by a
   smooth function of the height increments gives a section
   (`iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections`).
2. \(\delta_a(p(x))\in T\) for every \(x\), so
   \(\sum_s\chi_s(\delta_a(p(x)))=1\) and
   \(\sum_s e^{\langle s,\nu\rangle}\chi_s(\delta_a(p(x)))
   =e^{\langle\delta_a(p(x)),\nu\rangle}\). With
   `borelIwasawaHeightCharacter_mul_right` and
   `flatBorelFamily_eq_borelIwasawaHeightCharacter`, the flat families
   satisfy, for every \(\nu\) and \(x\),
   \(F_f(\nu)(xh)=\sum_s e^{\langle s,\nu\rangle}F_{f_s}(\nu)(x)\) and
   \(F_{R(h)f}(\nu)(x)=\sum_s F_{f_s}(\nu)(x)\).
3. In the convergence chamber the integrands are integrable
   (`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`). The
   intertwining integral commutes with right translation
   (`borelIntertwiningIntegral_comp_right`). The assumed formula then gives
   \(Iw\,\nu\,f\,(gh)=\sum_s E_s(\nu)\,Iw\,\nu\,f_s\,g\) and
   \(Iw\,\nu\,(R(h)f)\,g=\sum_s Iw\,\nu\,f_s\,g\). Here
   \(E_s(\nu)=e^{\langle s,\nu\rangle}\,H_\nu(g)\,H_\nu(gh)^{-1}\), where
   \(H_\nu(x)\) is the height character of the reversed parameter at the
   chosen Iwasawa diagonal of \(p(x)\). It is entire
   (`differentiable_borelHeightCharacter`), nonvanishing, and equal to
   \(1\) at \(\nu=0\).
4. Both sides of both identities are meromorphic with domain \(V\)
   (`isMeromorphicOn_differentiable_mul`, `isMeromorphicOn_sum`). They agree
   on the open nonempty convergence chamber, so they agree on \(V\)
   (`IsMeromorphicOn.eq_of_eqOn_isOpen`).
5. Multiply by the normalizing factor and pass to the limit at \(0\) along
   the residue filter. Since \(E_s(\nu)\to1\), both
   \(\tilde I f\,(gh)\) and \(\tilde I(R(h)f)\,g\) equal
   \(\sum_s\tilde I f_s\,g\) by uniqueness of limits.
