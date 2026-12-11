# The Borel height of the complex lift and the flat shift

Over a totally imaginary number field \(K\), let `D` be restricted product cocycle data for
\(\mathrm{GL}_r(\mathbb A_K)\) and `j : KPComplexPlaceLiftFamily D` a family of homomorphisms
\(j_v : \mathrm{GL}_r(\mathbb C) \to \widetilde G_v\) that are sections of the local projections
(`hsec`). Write `p` for `kpNumberFieldAdelicProjection D` and \(h_\nu\) for the Borel height
character `borelIwasawaHeightCharacter ν` on \(\mathrm{GL}_r(\mathbb A_K)\). The module computes
\(h_\nu\) on the projections of the complex lift `kpAdelicComplexLift D j x` and combines it with
the flat shift of complex principal series families. Over a totally imaginary field this is the
identity behind the factorization of Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES
59, 1984), §II.2, pp. 121–122: the archimedean part of the flat section \(f_\nu\) is the tensor
product of the complex sections \(F_v(s_v + \nu)\). The statements are internal steps, not
literature statements.

`IsKPComplexFlatFamily k F` (from `KPComplexJacquetFunctionalEquationStatement`) says that every
\(F(s)\) lies in the principal series of \(\mathrm{GL}_r(\mathbb C)\) with angular weights \(k\) and
exponents \(s\), and that \(F(s)\) and \(F(s')\) agree on the unitary group \(U(r)\).

## Results

- `kpAdele_ext`: an adele is determined by its components `kpAdeleEval v` at all places.
- `kpAdelicGLEval_inr_eq_archimedeanCompletionComponent`: the component of an adelic matrix at an
  archimedean place, in the two available forms.
- `IsKPComplexFlatFamily.apply_add_iwasawa` (**flat shift**): for \(\kappa \in U(r)\), diagonal
  units \(a\) and \(u\) upper unitriangular,
  \[
  F(s + \nu)(\mathrm{diag}(a)\, u\, \kappa) = \prod_i \bigl(|a_i|^2\bigr)^{\nu_i}\,
  F(s)(\mathrm{diag}(a)\, u\, \kappa).
  \]
- `projection_kpComplexSplitting_eq_symm`: the projection of \(j_v(g)\) is the local matrix of
  \(g\).
- `kpAdelicGLEval_inr_projection_kpAdelicComplexLift`,
  `kpAdelicGLEval_inl_projection_kpAdelicComplexLift`: the components of
  \(p(\texttt{kpAdelicComplexLift}\ D\ j\ x)\) are the local matrices of \(x_v\) at the complex
  places and \(1\) at the finite places.
- `projection_localEmbedding_kpComplexSplitting`: the projection of the local embedding of
  \(j_v(g)\) is the inclusion of \(g\) at the archimedean place \(v\) (`ArchimedeanPlaceModel`).
- `projection_kpAdelicComplexLift_mem_standardCompact`: if every \(\kappa_v\) is unitary, the
  projection of the lift of \(\kappa\) lies in the standard maximal compact subgroup.
- `iwasawaNorm_projection_kpAdelicComplexLift`: for \(x_v = \mathrm{diag}(a_v)\, u_v\,
  \kappa_v\) with \(\kappa_v\) unitary, the \(i\)-th Iwasawa norm of the projection of the lift of
  \(x\) is \(\prod_v |a_{v,i}|^2\).
- `borelIwasawaHeightCharacter_projection_kpAdelicComplexLift`: in the same situation,
  \(h_\nu(p(\texttt{kpAdelicComplexLift}\ D\ j\ x)) =
  \prod_v \prod_i (|a_{v,i}|^2)^{\nu_i}\).
- `borelIwasawaHeightCharacter_mul_prod_flat`: for flat families \(F_v\) with weights \(k_v\),
  every \(s\), \(\nu\) and every \(x \in \prod_v \mathrm{GL}_r(\mathbb C)\),
  \[
  h_\nu\bigl(p(\texttt{kpAdelicComplexLift}\ D\ j\ x)\bigr) \prod_v F_v(s_v)(x_v) =
  \prod_v F_v(s_v + \nu)(x_v).
  \]

## Proofs

The flat shift compares the two principal series transformation laws
(`principalSeriesCharacter`) at \(\mathrm{diag}(a)\,u\) and uses that \(F(s+\nu)\) and \(F(s)\)
agree at \(\kappa\); the ratio of the characters is \(\prod_i (|a_i|^2)^{\nu_i}\) by
`Complex.cpow_add`. The components of the projection of the lift come from
`coverMap_kpComplexLiftFamily_apply` and `kpAdelicGLEval_projection_coverMap`. For the Iwasawa
norms, the projection of the lift of \(\mathrm{diag}(a_v)u_v\kappa_v\) is a Borel element times an
element of the standard compact subgroup, so `iwasawaNorm_borel_mul_compact` reduces the norm to
the idele absolute value of the diagonal entry, whose finite components are \(1\) and whose
component at the complex place \(v\) is \(|a_{v,i}|^2\) (a complex place has multiplicity \(2\)).
For the last result, every \(x_v\) has an Iwasawa decomposition
(`Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary`);
the product of the flat shifts at the places is the height character of the lift.
