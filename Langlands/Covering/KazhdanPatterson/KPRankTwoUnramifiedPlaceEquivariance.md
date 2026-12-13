# Torus equivariance of Whittaker coefficients at an unramified place

The module `KPRankTwoUnramifiedPlaceEquivariance` proves the equivariance part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131) at a finite place \(v\)
with \(|n|_v=1\), for a weakly dominant torus element. The argument follows the proof in KP:
at such a place the local component of the residual (theta) representation is the unramified
exceptional representation \(V_0(\omega_v)\). Its vectors fixed by the integral group \(K^*_v\)
satisfy the averaging formula of KP Proposition I.4.3, which the Library states as
`KPExceptionalSphericalAveragingStatement`. Every result below that uses Proposition I.4.3
takes that statement as a hypothesis `hsph`; this module does not prove it.

Notation. \(D_0\) is the adelic cocycle data `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`
built with the Hilbert symbol, \(E\) its adelic cover, \(\sigma_v\) the local cocycle at \(v\)
(`WeilHilbertSymbol.kpFinitePlaceLocalCocycle`), \(e_v\) the identification of the local
cover with the cover of \(D_0\) at \(v\) (`WeilHilbertSymbol.kpFinitePlaceCoverEquiv`), and
\(j_v\) the embedding of the local cover into \(E\)
(`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`). \(D_v\) is the integral splitting data
`WeilHilbertSymbol.kpFinitePlaceIntegralSplitData` at \(v\), and \(K^*_v\) its lifted integral
subgroup `(D_v).lift.range`. \(W(\varphi)(h)\) is the Whittaker coefficient
`borelWhittakerCoefficient U ψ φ h`, \({}^{w_0}\omega\) is `kpEisensteinWeylCharacter` at the
longest permutation `Fin.revPerm`, and \(\delta_B^{1/2}\) is `borelHalfModulus`.

## Local helper results

* `diagonalUnits_mem_integralSubgroup_of_mem_unitGroup`: over a valued field, a diagonal
  matrix whose diagonal entries are units of the valuation ring lies in the integral linear
  group \(GL_r(\mathcal O)\). The entries of the matrix and of its inverse are the \(a_i\) and
  the \(a_i^{-1}\), all in \(\mathcal O\).
* `exists_isProbabilityMeasure_kpBorelRadical_inf_lift_range`: over a nonarchimedean local
  field, for normalized integral splitting data (`IsKPNormalizedIntegralSplitData`), the
  intersection \(N^*_+\cap K^*\) of the lifted unipotent radical of the Borel subgroup with
  the lifted integral subgroup carries a Haar probability measure. \(K^*\) is compact and
  \(N^*_+\) is closed, so the intersection is a compact group, and its normalized Haar measure
  `Measure.haarMeasure` of the whole group has mass one.
* `kpFinitePlace_residueNormalizedAbsoluteValue_natCast`: at a finite place with
  \(|n|_v=1\) (a place of `kpNumberFieldTamePlaces`), the normalized absolute value of \(n\) in
  the completion is \(1\). Both \(n\) and \(n^{-1}\) are integral, so \(n\) is a unit of the
  valuation ring.

## The unramified local component

* `kpFinitePlaceUnramifiedRealization_of_isotypic` (for \(GL_{r+1}\)): let \(\omega\) be a
  continuous exceptional character of `kpPowerCenterPreimage D₀ c` equal to \(\varepsilon\) on
  the coefficients, and \(v\) a finite place with \(|n|_v=1\) where the projection of the local
  cover is a local homeomorphism and \(\omega\) is trivial on the image under \(j_v\) of the
  lifted integral level. Let \(W'\) satisfy `IsKPFinitePlaceExceptionalIsotypic` at \(v\), and
  assume `KPExceptionalSphericalAveragingStatement`. Then there are inducing data \(Q\) on
  \(D_v\) and a genuine smooth representation \(V\) of the local cover such that
  1. the central character of \(Q\) is \({}^{w_0}\omega\) through \(j_v\);
  2. for every Haar probability measure \(\mu\) on \(N^*_+\cap K^*_v\), every \(K^*_v\)-fixed
     vector \(v_0\) of \(V\), every central element \(z\) of the covered torus whose
     coordinates satisfy \(|z_i/z_j|_v\le 1\) for \(i<j\), and every linear functional
     \(\ell\),
     \[
       \int_{N^*_+\cap K^*_v}\ell\bigl(\pi(kz)v_0\bigr)\,d\mu(k)
         = Q(z)\,\delta_B^{1/2}(z)\,\ell(v_0);
     \]
  3. \(W'\) is isotypic of type \(V\) under right translation through \(j_v\).

  *Proof.* The topology of \(D_v\) agrees with the topology of the realization given by
  `kpFinitePlaceIrreducibleRealization_of_exceptional` (both are determined by the open
  \(n\)-th power map, `LocalSplitData.topology_eq_of_powerMapOpenAtOne`), so \(e_v\) is a
  homeomorphism for it. The character \(z\mapsto\omega(j_v z)\) of the centre of the covered
  torus is continuous and agrees with the coefficient character, so
  `KPPrincipalSeriesCharacter.exists_centralCharacter_eq` gives inducing data \(P\) with this
  central character. \(P\) is exceptional (`kpExceptionalLocalComponent`). It is unramified and
  normalized, because \(\omega\) is trivial on the image of the integral level and the diagonal
  matrices of \(n\)-th powers of units lie in \(GL_{r+1}(\mathcal O_v)\). The permutation
  section of the longest permutation lies in \(K^*_v\) (`permutationSection_mem_range`). The
  Library's Theorem I.2.9 (`kpExceptionalImage`) gives the image \(V_0\) of the intertwining
  integral. Proposition I.4.3 applied to \(P\) gives the averaging formula for \(V_0\), with
  the Weyl twist of \(P\) in place of \(Q\). The isotypy hypothesis applied to \(P\) gives
  item 3. Finally the central character of the Weyl twist is the conjugate character, which is
  \({}^{w_0}\omega\) through \(j_v\)
  (`kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding`).

## Integral unipotent elements at \(v\)

* `exists_norm_le_one_kpFinitePlaceAdelicEmbedding_eq_of_mem_lift_range` (rank two): an
  element \(x\) of \(N^*_+\cap K^*_v\) has the form \(j_v(x)=L\bigl(u(\mathbf 1_v(t))\bigr)\)
  with \(\|t\|_v\le 1\), for every lift \(L\) of the adelic upper unipotent radical
  (`IsUnipotentLift`). Here \(\mathbf 1_v(t)\) is the adele supported at \(v\) with
  component \(t\) (`kpAdeleSingle (.inl v) t`).

  *Proof.* \(x\) is the radical lift of a matrix \(C\) (`exists_kpTwoBlockRadicalLift_eq`), and
  \(t=C_{00}\) is the upper right entry of the projection of \(x\). Since \(x\in K^*_v\), this
  projection lies in \(GL_2(\mathcal O_v)\), so \(t\) is integral. The image under \(j_v\) of a
  radical lift is computed by `kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift`.

## Equivariance

* `borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified` (rank two): let
  \(\omega\), \(v\), \(W'\) and Proposition I.4.3 be as in the realization above. Let \(\psi\)
  be a continuous character of the adeles trivial on \(K\) and on \(\mathbf 1_v(y)\) for
  \(\|y\|_v\le 1\). Let \(W'\) consist of continuous functions left invariant under the
  rational splitting \(\sigma\), and let \(\varphi\in W'\) be right invariant under the image
  of the lifted integral level at \(v\). Let \(z\) be a central element of the covered torus at
  \(v\) with \(|z_0/z_1|_v\le1\) and \(j_v(z)\) in `kpPowerCenterPreimage D₀ c`. Let \(h\in E\)
  have diagonal projection \(P\) with \(\|P_{00,v}/P_{11,v}\|_v\le 1\). Then
  \[
    W(\varphi)\bigl(h\,j_v(z)\bigr)
      = {}^{w_0}\omega\bigl(j_v(z)\bigr)\,\delta_B^{1/2}\bigl(j_v(z)\bigr)\,W(\varphi)(h).
  \]

  *Proof.* The realization above gives \(Q\), \(V\), the averaging formula and the isotypy of
  \(W'\) of type \(V\). `exists_isProbabilityMeasure_kpBorelRadical_inf_lift_range` gives a Haar
  probability measure \(\mu\) on \(N^*_+\cap K^*_v\), and the preceding section writes the
  \(j_v\)-image of each of its elements as an integral unipotent adele. The isotypic averaging
  lemma `borelWhittakerCoefficient_mul_eq_of_isRightTranslationIsotypic` of
  `KPRankTwoSphericalWhittakerAveraging` then gives
  \(W(\varphi)(h\,j_v(z))=Q(z)\,\delta^{1/2}(z)\,W(\varphi)(h)\), with the local half modulus
  `kpBorelHalfModulus`. The central character of \(Q\) is \({}^{w_0}\omega\) through \(j_v\),
  and `kpBorelHalfModulus_eq_borelHalfModulus` identifies the local half modulus with the
  adelic one.

* `borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified_of_norm_le_one`
  (rank two): the same identity without the dominance condition on \(z\), when \(h\,j_v(z)\)
  also has diagonal projection \(P'\) with \(\|P'_{00,v}/P'_{11,v}\|_v\le 1\).

  *Proof.* If \(|z_0/z_1|_v\le 1\) this is the previous result. Otherwise
  \(|z_0/z_1|_v>1\), and \(z^{-1}\), whose coordinates are the inverses of those of \(z\)
  (`kpTorusCoordinates` is a homomorphism), satisfies \(|z_1/z_0|_v<1\). The previous result
  at the point \(h\,j_v(z)\) and the element \(z^{-1}\) gives
  \(W(\varphi)(h)=\chi(z)^{-1}\,W(\varphi)(h\,j_v(z))\), where
  \(\chi={}^{w_0}\omega\,\delta_B^{1/2}\) is a homomorphism. Multiplying by \(\chi(z)\) gives
  the claim.
