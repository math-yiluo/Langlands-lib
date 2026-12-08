# Classes of torus evaluations under a simple intertwiner

Let \(P\) be a principal series character of the \(n\)-fold Kazhdan–Patterson cover of
\(\mathrm{GL}_{r+1}(F)\) whose inducing subgroup is the tame subgroup \(\Omega_0\) =
`kpTameInducingSubgroup σ c`, and let \(I\) be the convergent simple intertwiner to the Weyl twist
by a lift \(g\) of \(s_i\), with transpose \(I^\sharp\) on torus functionals. The module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameMatrix` computes \(I^\sharp\) on a torus
evaluation \(\mathrm{ev}_b\) when the central character is exceptional. This file reads those
formulas on the cosets of \(\Omega_0\). These cosets are indexed by \(\mathbb Z^{r+1}/\Lambda\), with
the lattice \(\Lambda\) = `kpWhittakerLattice` of Kazhdan–Patterson, p. 77. The file proves two
properties of the range of \(I^\sharp\) in the coordinates \(\ell\mapsto\ell(\delta_x)\) of
`Langlands.Covering.KazhdanPatterson.KPTorusFunctionalCoordinates`:

- on a class fixed by the dot action of \(s_i\), every functional in the range vanishes;
- on a class \(m\) moved by \(s_i\), a functional in the range vanishes at \(m\) exactly when it
  vanishes at \(s_i[m]\).

These are the two facts about the simple operators that Kazhdan and Patterson use in
Corollary I.3.4 and the proof of Theorem I.3.5 (printed pp. 78–80). On a non-free orbit the
coefficient vanishes, and on a free orbit one value determines the others.

Notation: \(\varpi_0\) is the uniformizer `LocalField.uniformizer F` as a unit, \(\gamma_t\) is
`kpSimpleGaussTorus hn i hg t`, and \(\delta_x\) is `P.torusDelta hn x`.

## Orders

- `toAdd_orderHom_uniformizer`, `toAdd_orderHom_of_ord`: the normalized order used by
  `kpDiagonalOrder` agrees with `FML.ord`. Both are homomorphisms whose kernel is the group of
  integral units (`unitGroup_eq_ker_orderHom_of_localField`), so it suffices that the normalized
  order of \(\varpi_0\) is \(1\). That order is positive (`normalizedUnitOrder_pos_iff`). It
  divides \(1\), the normalized order of `localUniformizer F`, because that element is an integral
  unit times a power of \(\varpi_0\).
- `kpDiagonalOrder_mul`, `kpDiagonalOrder_apply_of_ord`: the order vector is additive and its
  entries are the orders of the coordinates.

## Classes

- `kpTameClass σ c x`: the class in \(\mathbb Z^{r+1}/\Lambda\) of the order vector of the diagonal
  coordinates of \(x\in\tilde T\). `kpTameClass_eq_iff`: two elements have the same class exactly
  when \(x^{-1}y\in\Omega_0\) (`kpWhittakerTameTorusQuotientEquiv`); `kpTameClass_surjective`.
- `Matsumoto.simpleSwap_castSucc`, `Matsumoto.simpleSwap_succ`, `Matsumoto.simpleSwap_apply_of_ne`: values of the
  simple transposition.
- `kpSimpleRootShift i k` is the vector \(-k\,e_i+k\,e_{i+1}\).
  `kpDiagonalOrder_torusUnits_kpSimpleGaussTorus`: the order vector of \(\gamma_t\) is
  `kpSimpleRootShift i (ord t)`, since its coordinates are \(-t^{-1}\) and \(t\) at \(i\) and
  \(i+1\). `kpDiagonalOrder_mulSingle_mul_inv` computes the order vector of
  \(\mathrm{diag}(ue_{i+1})\,\mathrm{diag}(ue_i)^{-1}\) in the same way.
- `kpDiagonalOrder_torusUnits_torusPermutationConj`: conjugation by a lift of \(w\) permutes the
  order vector. `kpDiagonalOrder_succ_sub_castSucc`: if \(m\) is the order vector of \(b\), the
  order \(e\) of the simple-root ratio of \(g^{-1}bg\) is \(m_{i+1}-m_i\).
- `kpDotAction_simpleSwap_apply`: the dot action of \(s_i\) is
  \(s_i[m]=m\circ s_i+(-e_i+e_{i+1})\).
- `kpTameClass_conj_mul_kpSimpleGaussTorus`: the Gauss-sum term of \(I^\sharp(\mathrm{ev}_b)\) is
  the evaluation at \(g^{-1}bg\,\gamma_{\varpi_0}\), whose class is \(s_i[\text{class of }b]\).
- `kpTameClass_conj_mul_kpSimpleGaussTorus_surviving`: the other term is the evaluation at
  \(g^{-1}bg\,\gamma_{\varpi_0^{-j_0}}\), whose class is that of \(b\). If \(m'\) is the order
  vector of this element, then \(m-m'=(-(e+j_0))e_i+(e+j_0)e_{i+1}\). Since \(n\mid e+j_0\), this
  vector lies in \(\Lambda\) (`mem_kpWhittakerLattice_of_dvd`).
- `kpTameClass_fixed_iff`: \(s_i\) fixes the class of \(b\) exactly when \(n\mid e-1\)
  (`kpWhittakerLatticeClass_fixed_iff`).
- `kpTameClass_kpSimplePartner`: the partner `kpSimplePartner σ i hg j₀ b` lies in the class
  \(s_i[\text{class of }b]\).

## Delta vectors and classes

`torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne` and
`torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq`: if the inducing subgroup is \(\Omega_0\),
the evaluation at \(z\) of \(\delta_x\) is zero when \(z\) and \(x\) have different classes, and
nonzero when they have the same class. This uses the normality of \(\Omega_0\).
`measureReal_lattice_zero_ne_zero`: the valuation ring has nonzero volume for an additive Haar
measure.

## The range of the transpose

The hypotheses are those of `kpWhittakerTranspose_simple_torusEvaluation_of_exceptional`
(exceptional central character, `KPSimpleUnitsCompatible`, a conductor-\(\mathcal O\) additive
character), together with `P.subgroup = kpTameInducingSubgroup σ c`.

- `kpWhittakerTranspose_simple_torusEvaluation_torusDelta_eq_zero`: \(I^\sharp(\mathrm{ev}_b)\)
  vanishes on \(\delta_x\) when the class of \(x\) is neither the class of \(b\) nor its image under
  \(s_i\). Both evaluations in the row formula are then at other classes.
- `kpWhittakerTranspose_simple_range_torusDelta_eq_zero_of_fixed`: if \(s_i\) fixes the class of
  \(x\), every \(\ell\) in the range of \(I^\sharp\) has \(\ell(\delta_x)=0\). By
  `eq_sum_torusEvaluationDual`, \(\ell\) is a combination of the rows \(I^\sharp(\mathrm{ev}_b)\).
  A row of a \(b\) in the class of \(x\) vanishes by
  `kpWhittakerTranspose_simple_torusEvaluation_eq_zero_of_dvd`, and every other row vanishes on
  \(\delta_x\) by the previous item.
- `kpWhittakerTranspose_simple_range_torusDelta_eq_zero_iff`: suppose \(s_i\) moves the class of
  \(x\) and \(x'\) lies in the class \(s_i[\text{class of }x]\). Then every \(\ell\) in the range has
  \(\ell(\delta_x)=0\) exactly when \(\ell(\delta_{x'})=0\). Consider the pair
  \((R_1,R_2)=(I^\sharp(\mathrm{ev}_x)(\delta_x),\,I^\sharp(\mathrm{ev}_x)(\delta_{x'}))\). By the row
  formula, \(R_1\) is the volume of the valuation ring times a nonzero evaluation, and \(R_2\)
  also carries \(q^{-1}\) and a nonzero Gauss sum (`gaussSum_residueAddChar_ne_zero`). Every row
  restricted to \((\delta_x,\delta_{x'})\) is a multiple of \((R_1,R_2)\):
  - for \(b\) in the class of \(x\), \(\mathrm{ev}_b\) is a multiple of \(\mathrm{ev}_x\);
  - for \(b\) in the class \(s_i[\text{class of }x]\), \(\mathrm{ev}_b\) is a multiple of the
    evaluation at the partner of \(x\), whose row is a multiple of that of \(x\)
    (`kpWhittakerTranspose_simple_torusEvaluation_kpSimplePartner`);
  - for every other \(b\), both entries vanish.

  Hence \((\ell(\delta_x),\ell(\delta_{x'}))=S\cdot(R_1,R_2)\) for a scalar \(S\).
