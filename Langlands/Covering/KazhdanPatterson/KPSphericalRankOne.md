# The standard intertwiner of a simple reflection on spherical vectors

This module carries out the rank-one computation in the proof of
Kazhdan–Patterson Proposition I.2.4 (D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), proof on pp. 63–65,
PDF pp. 30–32). It works on a Kazhdan–Patterson cover \(\widetilde G\)
of \(\mathrm{GL}_{m+1}(F)\) by \(\mu_n(F)\). The cover is given by a
central two-cocycle \(\sigma\), with local splitting data \(D\)
satisfying `IsKPNormalizedIntegralSplitData`. That is, the splitting is
defined on \(\mathrm{GL}_{m+1}(\mathcal O_F)\) and has the diagonal,
permutation and upper-unipotent restrictions of Proposition 0.1.3. Write \(K^*\) for `D.lift.range`, the lifted integral
subgroup. Let \(P\) be an inducing datum, and \(S_f\) the scalar value
(`KPPrincipalSeriesCharacter.scalarValue`) of a vector \(f\) of the
normalized genuine principal series of \(P\). Fix adjacent indices
\(k'=k+1\) and the transposition \(s=(k\,k')\).

The main result is `scalarValue_one_of_hasKPIntertwiningIntegral_simple`.
Make the following assumptions:

- \(P\) is canonical tame (`KPPrincipalSeriesCharacter.IsCanonicalTame`)
  and \(f\) is fixed by \(K^*\);
- \(g\in K^*\) lies over the permutation matrix of \(s\);
- the cocycle on the diagonal is `torusPairing H c` for a pairing \(H\)
  with values in \(\mu_n(F)\);
- integral units pair trivially under \(H\) (`hunit`), and every
  \(a\in F^\times\) whose order is not divisible by \(n\) pairs
  nontrivially with some integral unit (`htest`);
- \(\pi\) has order one and \(\lambda=\chi_{kk'}(\pi)\) satisfies
  \(|\lambda|<1\), where \(\chi_{kk'}\) is `kpRootPowerCharacter` of the
  central character of \(P\).

Let \(\mu_F\) be an additive Haar measure on \(F\) and put
\(m=\mu_F(\mathcal O_F)\). Let \(\mu\) be the Haar measure on the lifted
intertwining subgroup of \(g\) that gives its integral subgroup mass \(m\)
(`IsKPIntertwiningHaarMeasure`, here with \(\ell(s)=1\)). Let \(I\) be a
map realized by the standard integral with respect to \(\mu\)
(`HasKPIntertwiningIntegral`). Then
\[
 S_{If}(1)=m\,\frac{1-q^{-1}\lambda}{1-\lambda}\,S_f(1),
\]
where \(q\) is the residue cardinality. This is the evaluation of
\(\int_{N_s}v_0(sn)\,dn\) on pp. 64–65 of the source, for a vector fixed by
\(K^*\). Here the scalar value at \(1\) replaces the normalization
\(v_0(1)=1\).

## Integral elements

- `IsKPNormalizedIntegralSplitData.baseElement`, `lift_mem_range` and
  `projection_lift` regard an element of \(\mathrm{GL}_{m+1}(\mathcal O_F)\)
  as a point of the base of the splitting, and record that its lift lies
  in \(K^*\) over it.
- `IsKPNormalizedIntegralSplitData.kpTransvectionLift_mem`: for
  \(c\in\mathcal O_F\) the canonical lift \(\tilde x(c)\)
  (`kpTransvectionLift`) of \(1+cE_{kk'}\) lies in \(K^*\). The
  upper-unipotent condition puts the lift of the integral unipotent matrix
  into `kpWhittakerSubgroup`. There `kpUpperUnipotentLift_projection`
  identifies it with the canonical unipotent lift.
- `IsKPNormalizedIntegralSplitData.sectionMap_diagonalUnits_mem` and
  `lift_baseElement_permutation`: by the diagonal and permutation
  conditions, the
  cocycle sections over integral diagonal matrices lie in \(K^*\), and the
  lift of a permutation matrix is its section.

## The rank-one Bruhat decomposition

Let \(g\) lie over the permutation matrix of \(s\).

- `kpRankOneLower` is \(\kappa(c)=g^{-1}\tilde x(c^{-1})g\), lying over
  \(1+c^{-1}E_{k'k}\) (`permutation_inv_conj_transvectionUnit_simple`).
- `kpRankOneTorus` is
  \(\tau(c)=\tilde x(c^{-1})^{-1}\,g^{-1}\tilde x(c)\,\kappa(c)^{-1}\).
- `inv_mul_kpTransvectionLift_eq` is the group identity
  \(g^{-1}\tilde x(c)=\tilde x(c^{-1})\,\tau(c)\,\kappa(c)\).
- `projection_kpRankOneTorus`: for \(c\neq0\), \(\tau(c)\) lies over the
  diagonal matrix `kpRankOneDiagonal`, with \(-c^{-1}\) at \(k\), \(c\) at
  \(k'\) and \(1\) elsewhere. In rank one this is the matrix identity
  \[
   \begin{pmatrix}0&1\\1&c\end{pmatrix}
   =\begin{pmatrix}1&c^{-1}\\0&1\end{pmatrix}
    \begin{pmatrix}-c^{-1}&0\\0&c\end{pmatrix}
    \begin{pmatrix}1&0\\c^{-1}&1\end{pmatrix}.
  \]
  The source uses the same decomposition on p. 64, with the torus factor
  \(h_\alpha(\xi)\eta_0\) written first.
- `kpRankOneTorus_scale`: if \(b\) lies over \(\mathrm{diag}(t)\) and
  \(a=t_k^{-1}t_{k'}\), then \(\tau(ac)=(g^{-1}bg)^{-1}\tau(c)\,b\). This
  follows from `inv_mul_kpTransvectionLift_mul`, which conjugates
  \(\tilde x(c)\) by \(b\), applied to \(b\), \(g^{-1}bg\) and
  \(gbg^{-1}\).

No explicit value of the cocycle on \(\tau(c)\) is used. Scaling by
central elements takes its place below.

## Spherical vectors of a canonical tame datum

- `KPPrincipalSeriesCharacter.scalarValue_mul_of_mem_fixedVectors`: if
  \(f\) is fixed by \(K^*\) then \(S_f(yx)=S_f(y)\) for \(x\in K^*\).
- `KPPrincipalSeriesCharacter.scalarValue_inl_mul`: scalar values are
  genuine, \(S_f(\zeta y)=\varepsilon(\zeta)S_f(y)\).
- `KPPrincipalSeriesCharacter.scalarValue_units_mul_of_isCanonicalTame`:
  for a canonical tame datum, \(S_f(xy)=S_f(y)\) whenever \(x\) lies in
  the covered torus and in \(K^*\) with integral unit coordinates. Such
  \(x\) lies in the tame inducing subgroup
  (`mem_kpTameInducingSubgroup_of_units`), where the character is trivial
  on the intersection with \(K^*\). The half modulus is \(1\) there
  (`kpTorusHalfModulus_of_units`).

## Commutators and vanishing

- `centralExtension_mul_eq_inl_mul`: in a central extension, if \(x\) and
  \(y\) lie over commuting elements \(\bar x,\bar y\), then
  \(xy=\zeta\,yx\) with
  \(\zeta=\sigma(\bar x,\bar y)\sigma(\bar y,\bar x)^{-1}\).
- `KPPrincipalSeriesCharacter.scalarValue_eq_zero_of_cocycle_ne`: let
  \(f\) be fixed by \(K^*\) for a canonical tame datum. Let \(x\) lie over
  \(\mathrm{diag}(t)\), and let \(s\) be a tuple of integral units with
  \(\sigma(t,s)\neq\sigma(s,t)\). Then \(S_f(x)=0\). With \(\iota\) the
  section over \(\mathrm{diag}(s)\), right and left invariance give
  \(S_f(x\iota)=S_f(x)=S_f(\iota x)\). Since \(x\iota=\zeta\,\iota x\),
  this gives \(\varepsilon(\zeta)S_f(x)=S_f(x)\), and \(\varepsilon(\zeta)\neq1\)
  because \(\varepsilon\) is faithful.
- `torusPairing_kpRankOneDiagonal_mulSingle` and
  `torusPairing_mulSingle_kpRankOneDiagonal` evaluate `torusPairing H c`
  between \(\mathrm{diag}(-a^{-1},a)\) (in coordinates \(k,k'\)) and
  \(u\,e_k\). The results are \(H(-1,u)^c\) and \(H(u,a)H(u,-1)^c\); the
  determinant of the first tuple is \(-1\) (`prod_kpRankOneDiagonal`).
- `KPPrincipalSeriesCharacter.scalarValue_kpRankOneTorus_eq_zero`: if
  integral units pair trivially and \(H(u,z)\neq1\) for an integral unit
  \(u\), then \(S_f(\tau(z))=0\).

## Integrals over shells

- `mem_preimage_pow_mul_integer_iff` and
  `measure_preimage_pow_mul_integer`: \(\pi^{-j}\mathcal O_F\) is the set of
  elements of order at least \(-j\), and its Haar measure is \(q^j\) times
  that of \(\mathcal O_F\) (by `BaseChange.map_mul_residueAbsolute`).
- `integral_eq_of_shell`: suppose \(|l|<1\) and \(\varphi\) satisfies:
  - \(\varphi=S\) on \(\mathcal O_F\);
  - \(\varphi=0\) on each shell of order \(e<0\) with \(n\nmid e\);
  - \(\varphi=q^{-n(j+1)}l^{j+1}S\) on the shell of order \(-n(j+1)\).

  Then
  \[
   \int_F\varphi\,d\mu_F=\mu_F(\mathcal O_F)\,\frac{1-q^{-1}l}{1-l}\,S .
  \]
  The shell \(E_j\) of order \(-n(j+1)\) has measure
  \(q^{n(j+1)}(1-q^{-1})\mu_F(\mathcal O_F)\). The integral is the sum of
  the integrals over \(\mathcal O_F\) and the \(E_j\), interchanged with
  the sum by `integral_tsum_of_summable_integral_norm`. The result is
  \(\mu_F(\mathcal O_F)S\bigl(1+(1-q^{-1})\sum_{j\ge0}l^{j+1}\bigr)\).

## The rank-one integral

Let \(g\in K^*\) lie over the permutation matrix of \(s\), and let \(f\) be
fixed by \(K^*\) for a canonical tame datum. Put
\(\varphi(z)=S_f(g^{-1}\tilde x(z))\).

- On \(\mathcal O_F\), \(\varphi(z)=S_f(1)\)
  (`scalarValue_inv_mul_kpTransvectionLift_of_mem_integer`), since
  \(g^{-1}\tilde x(z)\in K^*\).
- For \(z^{-1}\in\mathcal O_F\), \(\varphi(z)=S_f(\tau(z))\)
  (`scalarValue_inv_mul_kpTransvectionLift_eq_torus`). In the
  decomposition, \(\kappa(z)\in K^*\) is removed on the right and
  \(\tilde x(z^{-1})\) on the left by unipotent invariance.
- If the order of \(z\) is negative and not divisible by \(n\), `htest`
  gives an integral unit \(u\) with \(H(u,z)\neq1\), so
  \(\varphi(z)=0\).
- `scalarValue_kpRankOneTorus_pow_mul`: for an integral unit \(u\),
  \(S_f(\tau(\pi^{-nJ}u))=q^{-nJ}\chi_{kk'}(\pi)^J S_f(1)\). Take \(b\) the
  section over \(\mathrm{diag}(e_{k'}\pi^{-J})^n\). By
  `kpRankOneTorus_scale`, \(\tau(\pi^{-nJ}u)=(g^{-1}bg)^{-1}\tau(u)\,b\).
  By `conj_sectionMap_diagonalUnits_mulSingle_pow`, \(g^{-1}bg\) is the
  section over \(\mathrm{diag}(e_k\pi^{-J})^n\). Both sections are values
  of `kpTorusPowerSection`, so they are central in the covered torus. The
  product \(Z=(g^{-1}bg)^{-1}b\) is the power section at
  \(\pi^{J(e_k-e_{k'})}\), and \(\tau(\pi^{-nJ}u)=Z\,\tau(u)\). The
  character of \(P\) at \(Z\) is \(\chi_{kk'}(\pi)^J\). Its half modulus is
  \(q^{-nJ}\), because \(Z\) lies over the \(nJ\)-th power of the lifted
  simple coroot at \(\pi\) (`kpTorusHalfModulus_torusLift_simple`).
  Finally \(\tau(u)\in K^*\) (`kpRankOneTorus_mem_of_mem_unitGroup`).
- `integral_scalarValue_inv_mul_kpTransvectionLift` combines these with
  `integral_eq_of_shell` to obtain
  \(\int_F\varphi\,d\mu_F=m(1-q^{-1}\lambda)/(1-\lambda)\,S_f(1)\).
- `scalarValue_one_of_hasKPIntertwiningIntegral_simple` transfers this to
  the realized intertwiner. The measure on the lifted intertwining subgroup
  is the coordinate measure (`eq_kpInversionMeasure`,
  `integral_kpInversionMeasure`). For a simple reflection the coordinate is
  \(\tilde x(z)\) (`kpInversionLift_simpleReflection`), and the product
  measure over the single inverted root is \(\mu_F\).

These steps follow the source's "second case" on pp. 64–65. That case
uses the decomposition \(s^{-1}n=b(n)\eta(n)k_1(n)\) and the sum over
\(\xi=\pi^{-j}x\) with \(j\equiv0\pmod n\) and \(j>0\), giving formula (2).
The Lean proof also proves that the contributions of the orders not
divisible by \(n\) vanish, which is the role of `htest`.
