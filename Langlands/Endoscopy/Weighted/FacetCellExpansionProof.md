# Proof of the cell expansion of a parabolic orbital integral

The theorem `Langlands.Endoscopy.Weighted.Facet.cellExpansion` proves
[`CellExpansionStatement`](FacetCellExpansion.md): the orbital integral
`Inherited.Parabolic.orbitIntegral` over \(T_z\backslash G(F)\), whose integrand
carries the face weight \(v^Q_M\) and a left \(Q(F)\)-invariant factor \(\Phi\),
equals
\[
\sum_j \operatorname{mes}\bigl(L(F)\cap n_jKn_j^{-1}\bigr)^{-1}\,
I_{Q,n_j}(\varphi,\chi_j),
\]
where \(I_{Q,n}\) is `Inherited.Parabolic.integral`, the left side of Lemma 5.4.
This is the step from the integral \(J_{v',\Sigma_Q,\Sigma_{S'}}\) to formula
(14) in the proof of Proposition 6.9 of J.-L. Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), no. 5, §6.9. The source says it follows from "the same
computation as in the proof of Lemma 5.3". The Lean proof follows that
computation. It takes the expansion over the cells from
`Inherited.Parabolic.integral_eq_sum_cells` (module `FacetLeviCells`) and
rewrites each cell term as the integral \(I_{Q,n_j}\).

Write \(n=n_j\) for the representative `(r j).n`, \(K\) for the compact
`U.compact.K`, \(K_j=nKn^{-1}\) for the moved compact `(r j).moved.compact.K`,
\(dg\) for the Haar measure `RationalLie.groupHaar Y.base.model` of \(G(F)\), and
\(f\) for the integrand of `orbitIntegral` on \(T_z\backslash G(F)\), without
the discriminant factor \(D^G(z)\).

## Matching the stabilizer measures

`integral_eq_sum_cells` asks that the Haar measure `mL.dt` on the stabilizer of
\(z\) in \(L(F)\) be the image of the Haar measure `m.dt` on the stabilizer in
\(G(F)\) under the inverse of the isomorphism `J.centralizerEquiv z hz`. Both
measures give mass one to the largest compact subgroup (`mL.standard`,
`m.standard`). So `measurePreserving_of_largestCompact` (module
`LocalOrbitIndependenceProof`) shows that `J.centralizerEquiv z hz` carries
`mL.dt` to `m.dt`. Composing with the inverse gives the required equation. This
lemma needs the stabilizer in \(G(F)\) to be locally compact and second
countable. Both follow because the stabilizer is closed, by
`RationalLie.stabilizerStatement`, and \(G(F)\) is locally compact and second
countable.

## The expansion over the cells

The integrand \(f\) is integrable for `m.ν` by hypothesis. By
`integral_eq_sum_cells` the integral of \(f\) is the sum over \(j\) of
\[
\bigl(\operatorname{mes}(L(F)\cap K_j)\,\operatorname{mes}(N(F)\cap K_j)\bigr)^{-1}
\int f\bigl(T_z\,l\,u(b)\,y\,n\bigr)\;d(\mathit{mL}.\nu)(T_z l)\,du(b)\,dg|_{K_j}(y),
\]
the integral being over the product measure on
\((T_z\backslash L(F))\times N(F)\times K_j\). After multiplication by \(D^G(z)\),
the theorem compares this sum with the right side term by term.

## One cell

*Fubini.* The lemma `CellExpansion.integral_prod_rotate` reorders an integral
for a product measure \(m_1\otimes(m_2\otimes m_3)\) of three σ-finite measures
as \(\int_{c}\int_{a}\int_{b}\). It does this by transport along the measurable
equivalence \(X_3\times X_1\times X_2\cong X_1\times X_2\times X_3\) and two
applications of `integral_prod`. The integrability it needs is
`Inherited.Parabolic.integrable_cell`. The measures are σ-finite because the
orbit measure `mL.ν` is regular on a σ-compact quotient, and the Haar measures
are σ-finite.

*Conjugation.* The lemma `CellExpansion.setIntegral_conj` changes variables by
\(y=nxn^{-1}\) between integrals over open subgroups \(A\) and \(B\) with
\(y\in B\iff n^{-1}yn\in A\). Here \(n\) lies in an open subgroup of Haar mass
one. Left translation preserves a Haar measure. The lemma
`CellExpansion.integral_mul_right` shows that right translation by \(n\)
preserves it too. By `Measure.map_right_mul_eq_modularCharacterFun_smul`, the
image under right translation is the Haar measure times the modular character
at \(n\). Evaluating both sides on the open subgroup, which is invariant under
right translation by \(n\) and has mass one, gives a modular character of one.
The proof applies these lemmas with:

- the subgroup of integral points of the model, of mass one for \(dg\) by
  `RationalLie.groupHaar_self`;
- the integrality of \(n\), `(r j).integral`;
- \(A=K\) and \(B=K_j\), with the membership criterion `U.mem_conjugate` for the
  graded motion `(r j).graded.carries`.

*The integrands.* Fix \(x\in K\) and put \(y=nxn^{-1}\), so that \(nx=yn\) and
\(u(b)\,n\,x=u(b)\,y\,n\). Fix a class \(T_zl\) and \(b\in N(F)\), and put
\(g=u(b)\,y\,n\). Write \(lg\) for `rationalPoints.map J.l l * g`, \(z_L\) for
`J.point z`, \(z_G\) for `Lie.targetMapLinear Y.i F z` and \(\iota_L\) for
`Lie.targetMapLinear J.l F`. The three factors of the integrand of \(I_{Q,n}\)
at \((T_zl,b,x)\) match the three factors of \(f\) at \(T_z\,lg\):

- *The test function.* `J.test z f g` at the class of \(l\) is
  \(f\bigl(g^{-1}\cdot\iota_L(l^{-1}\cdot z_L)\bigr)\). By
  `GeometricLie.target_smul` and `J.map_point` this is
  \(f\bigl((lg)^{-1}\cdot z_G\bigr)\), the value of `orbitFunction` at the class
  of \(lg\).
- *The weight.* `J.weight z hL g` at the class of \(l\) is `J.faceWeight` of
  \(lg\) by `weight_mk`. By `orbitWeight_mk` (module `LeadingFaceOrbit`) this is
  `J.orbitWeight z hz hL` at the class of \(lg\).
- *The height factor.* The hypothesis on \(\chi_j\) at \(x\in K\) gives
  \(\chi_j(H_Q(nx))=\Phi(nx)=\Phi(yn)\). Left \(Q(F)\)-invariance gives
  \(\Phi(yn)=\Phi(l\,u(b)\,y\,n)\), which is `J.orbitDescend z hz Φ hΦ` at the
  class of \(lg\).

Here `J.orbitPoint_mk` identifies `J.orbitPoint z g` at the class of \(l\) with
the class of \(lg\).

## The constants

Since `Inherited.Parabolic.integral` is
\(D^G(z)\,\operatorname{mes}(N(F)\cap K_j)^{-1}\) times the triple integral, each
cell term equals \(\operatorname{mes}(L(F)\cap K_j)^{-1}\,I_{Q,n_j}\). The final
step is a ring identity after `Complex.real_smul` and `push_cast`.
