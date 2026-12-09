# Rational elements of the covered torus modulo box subgroups

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity, and consider the Kazhdan–Patterson adelic cover of
\(\mathrm{GL}_r(\mathbb A_K)\), whose local cocycles are pulled back
from \(\mathrm{SL}_{r+1}(K_v)\) to \(\mathrm{GL}_r(K_v)\) along the
determinant embedding and then multiplied by the determinant twist
\(H_v(\det g,\det h)^{c+1}\), where \(H_v\) is the place pairing
(`kpNumberFieldAdelicCocycleData`). As in the modules
`KPExceptionalGlobalizationLocalBox` and
`KPExceptionalGlobalizationBoxProduct`, the Steinberg kernel maps
\(\rho_v\) are assumed to send each coroot defect \(D_\alpha(a,b)\) to
\(H_v(a,b)^{-1}\) (hypothesis `hcoeff`). Under the injectivity hypothesis
`hTor` the cover splits over \(\mathrm{GL}_r(K)\) by the rational lift
\(\sigma\) = `kpNumberFieldAdelicRationalLift`.

The main result, `eq_one_of_inl_eq_mul_rationalLift`, shows that the
box product of `KPExceptionalGlobalizationBoxProduct`, the rational
diagonal elements of the power center and the elements of the box
product of \(n\)-th powers with determinant \(1\) at every place
together meet the coefficients \(\mu_n\) only in \(1\), given an
arithmetic hypothesis on global units at auxiliary places.

## Integrality

- `algebraMap_mem_kpNumberFieldIntegralRings_iff`: at a finite place
  \(v\), the image of \(x\in K\) in \(K_v\) is integral exactly when
  \(v(x)\le 1\) for the valuation of \(K\) at \(v\). The norm of the
  completion restricts to the absolute value `adicAbv` attached to \(v\).
- `exists_integerUnitsMap_eq_of_forall_mem_units`: an element of
  \(K^\times\) whose image is an integral unit at every finite place is
  (the image of) a unit of the ring of integers.
- `isLocalPower_of_map_eq_pow`: an element of \(K^\times\) that is a
  \(k\)-th power in the completion `placeCompletion` at a finite place is
  a local \(k\)-th power `IsLocalPower` there, which is phrased in the
  adic completion. The two completions are identified by
  `finitePlaceCompletionRingEquiv`.
- `det_diagonalUnits`, `diagonalUnits_injective`: the determinant of a
  diagonal matrix is the product of its entries, and a diagonal matrix
  determines its entries.
- `map_integerUnitsMap_mem_units`: a global unit is an integral unit at
  every place.

## Rational lifts in the box products

- `coefficient_pow_eq_one`: every element of \(\mu_n\) has \(n\)-th
  power \(1\).
- `kpAdelicCorootLift_pow_mem_kpPowerBoxProduct`: for \(i\ne j\) and an
  idele \(a\), the adelic coroot lift `kpAdelicCorootLift` at \(a^n\)
  lies in the box product of \(n\)-th powers `kpPowerBoxProduct`. Its
  local components are the local coroot lifts at \(a_v^n\)
  (`exists_kpAdelicCorootLift_family`), which lie in the local box
  subgroups (`kpLocalCorootLift_pow_mem_kpLocalBoxSubgroup`).
- `kpNumberFieldAdelicRationalLift_diagonal_right`: \(\sigma\) of a
  rational diagonal matrix lies, at each place \(v\), over the diagonal
  matrix of the images of the entries in \(K_v\).
- `rationalLift_pow_mem_kpExceptionalBoxProduct`: let \(\gamma\) be a
  tuple in \((K^\times)^r\) whose entries are integral units at every
  place, and such that at the places \(v\in T\setminus S\) the product
  \(\prod_k\gamma_k^{n^2}\) is the \(2n^2\)-th power of an integral unit
  of \(K_v\). Let every place outside \(S\) be prime to \(n\). Then
  \(\sigma(\operatorname{diag}\gamma^n)^n\) lies in
  `kpExceptionalBoxProduct S T`.

  Proof. Write \(\sigma(\operatorname{diag}\gamma^n)\) as the image of a
  restricted family \(f\). At each place \(f_v\) lies over
  \(\operatorname{diag}\beta^n\), with \(\beta\) the image of \(\gamma\),
  and the torus pairing of \(\beta^n\) with itself is trivial. So
  \(f_v^n\) lies in the box subgroup over any box containing
  \(\beta^{n^2}\) (`pow_mem_kpLocalBoxSubgroup`). At \(v\in S\) this box
  is `kpUnitPowerBox n v`. At tame \(v\in T\setminus S\) it is
  `kpAuxiliaryBox (2 * n ^ 2) v`, by the hypothesis on
  \(\prod_k\gamma_k^{n^2}\). Elsewhere \(f_v^n\) lies in the box subgroup
  of \(n\)-th powers with trivial coefficient, hence in the lifted level
  (`mem_liftedLevel_of_left_eq_one`).
- `kpCorootTuple_eq_ite`: the coroot tuple `kpCorootTuple i j a`, for
  \(i\ne j\), has entry \(a\) at \(i\), \(a^{-1}\) at \(j\) and \(1\)
  elsewhere.
- `rationalLift_mem_kpPowerBoxProduct`: let \(t\in(K^\times)^r\) have
  \(\prod_k t_k=1\), and let its image in \((\mathbb A_K^\times)^r\) lie
  in the power center `torusScalarPowerSubgroup`. Then
  \(\sigma(\operatorname{diag}t)\) lies in `kpPowerBoxProduct`.

  Proof. For \(r=0\) the matrix is the identity. Otherwise \(t=b^n\) for
  some \(b\in(K^\times)^r\)
  (`exists_pow_eq_of_unitEmbedding_mem_torusScalarPowerSubgroup`). Since
  \(\prod_k t_k=1\), the tuple \(t\) is the product over \(k\ne j_0\) of
  the coroot tuples \(\mathrm{kpCorootTuple}\,k\,j_0\,(t_k)\)
  (`prod_erase_kpCorootTuple`). By `kpAdelicCorootLift_rational`, the
  rational lift of each factor is the adelic coroot lift at \(b_k^n\),
  which lies in `kpPowerBoxProduct` by the first item.

## The main step

`units_of_mem_kpExceptionalBoxFamily`: let every place outside \(S\) be
prime to \(n\). If an element of the local factor
`kpExceptionalBoxFamily S T v` lies over \(\operatorname{diag}\tau\),
then every \(\tau_k\) is an integral unit. If moreover \(v\in T\setminus
S\), then \(\prod_k\tau_k\) is the \(2n^2\)-th power of an integral unit.
The three cases of the local factor give this: the boxes
`kpUnitPowerBox` and `kpAuxiliaryBox` consist of tuples of integral
units, and the lifted level lies over \(\mathrm{GL}_r(\mathcal O_v)\).

`eq_one_of_inl_eq_mul_rationalLift`: let every place outside \(S\) be
prime to \(n\). Let \(T'\) be a finite set of finite places with
\(T'\subseteq T\setminus S\), such that every global unit that is a local
\(2n^2\)-th power at all places of \(T'\) is an \(n^2\)-th power of a
global unit. Let

- \(w\) be in `kpExceptionalBoxProduct S T`,
- \(t\in(K^\times)^r\) have image in the power center
  `torusScalarPowerSubgroup`,
- \(x\) be in `kpPowerBoxProduct` with determinant \(1\) at every place,
- \(a\in\mu_n\) satisfy \(\iota(a)=w\,\sigma(\operatorname{diag}t)\,x\).

Then \(a=1\).

Proof. For \(r=0\), \(\sigma(\operatorname{diag}t)=1\) and
`eq_one_of_inl_eq_mul` applies. Otherwise fix an index \(j_0\).

1. At each place \(v\), \(x\) lies over a diagonal matrix
   \(\operatorname{diag}U_v\) with \(\prod_kU_{v,k}=1\), and \(w\) is the
   image of a restricted family \(f\). Since \(\iota(a)\) lies over the
   identity, \(f_v\) lies over \(\operatorname{diag}\tau_v\) with
   \(\tau_v=(t\,U_v)^{-1}\), where \(t\) is read in \(K_v\).
2. By `units_of_mem_kpExceptionalBoxFamily`, each \(\tau_{v,k}\) is an
   integral unit. So \(d=\prod_kt_k=(\prod_k\tau_{v,k})^{-1}\) is an
   integral unit at every place, and a \(2n^2\)-th power of an integral
   unit at the places of \(T\setminus S\). Hence \(d\) is a global unit,
   and a local \(2n^2\)-th power at the places of \(T'\).
3. By the hypothesis on \(T'\), \(d=Y^{n^2}\) for a global unit \(Y\).
   Let \(\gamma\) have entry \(Y\) at \(j_0\) and \(1\) elsewhere. Then
   \(\prod_k\gamma_k^{n^2}=d\), and
   `rationalLift_pow_mem_kpExceptionalBoxProduct` puts
   \(G=\sigma(\operatorname{diag}\gamma^n)^n\) in
   `kpExceptionalBoxProduct S T`.
4. The tuple \(t'=t/\gamma^{n^2}\) has \(\prod_kt'_k=1\) and lies in the
   power center, because \(\gamma^{n^2}\) has entries that are
   \(n\)-th powers. By `rationalLift_mem_kpPowerBoxProduct`,
   \(\sigma(\operatorname{diag}t')\) lies in `kpPowerBoxProduct`.
5. Since \(\sigma\) and the diagonal embedding are homomorphisms,
   \(\sigma(\operatorname{diag}t)=G\,\sigma(\operatorname{diag}t')\). So
   \(\iota(a)=(wG)(\sigma(\operatorname{diag}t')x)\), with the first
   factor in `kpExceptionalBoxProduct S T` and the second in
   `kpPowerBoxProduct`. Then `eq_one_of_inl_eq_mul` gives \(a=1\).

## Origin

This step is an auxiliary construction, derived here and not taken from
the literature. It serves to globalize exceptional central characters of
the Kazhdan–Patterson cover (D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984); Theorem II.2.1, p. 118,
starts from a global exceptional quasicharacter, and Corollary II.2.6,
p. 127, deduces local results from it). A genuine character of the
center of the covered torus is to be defined to be trivial on the
rational elements of that center, on the intersection of the box product
with that center, and on the elements of that center in the box product
of \(n\)-th powers with determinant \(1\) at every place. The result
shows that these subgroups do not force \(\mu_n\) to be killed. The hypothesis on \(T'\) is a statement of
Chevalley type about global units that are local powers. The
determinant \(d\) of the rational element need not be an \(n^2\)-th
power, so the auxiliary places \(T\) enter the box product with the
finer level of \(2n^2\)-th powers.
