# A tame unit-symmetric realization of a central character

Before Lemma I.3.3, Kazhdan and Patterson (*Metaplectic forms*, Section I.3, printed p. 77) take
the standard maximal isotropic subgroup \(H_*\) of Section I.1 and choose an extension \(\omega'\)
of the central character \(\omega\) to \(H_*\) that is trivial on the canonical lifts of the integral
coroot diagonals. This file proves the corresponding existence statement in the form used by
`Langlands.Covering.KazhdanPatterson.KPWhittakerTameExceptionalRank`: every genuine principal
series datum whose root power characters are trivial on the integral units, in particular every
exceptional one, has the same central character as a datum that is tame and unit-symmetric
(`KPPrincipalSeriesCharacter.IsTameUnitSymmetric`).

Notation: \(\widetilde T\) is the covered diagonal torus `leviPreimage (singletons (r + 1)) σ`,
\(Z\) its centre, \(s(t)\) the distinguished lift `torusSection σ t` of `diag(t)`, and
\(\Omega_0\) the tame inducing subgroup `kpTameInducingSubgroup σ c`. The hypotheses are that
\(H\) is the Hilbert symbol of order \(n\) or its inverse, that \(|n| = 1\), that the cocycle on the
torus is `torusPairing H c`, and that \(\sigma\) has a normalized integral splitting \(D_0\)
(`IsKPNormalizedIntegralSplitData`). The splitting \(D_0\) only enters through the subgroup
\(D_0(\mathrm{GL}_{r+1}(\mathcal O))\) and the identity \(D_0(\mathrm{diag}(t)) = s(t)\) for integral
\(t\); the principal series datum itself may use any local splitting.

## Preliminaries

- `hilbert_forall_eq_one_iff_exists_pow`: the left radical of the Hilbert symbol (or its inverse)
  is the subgroup of \(n\)-th powers, by the nondegeneracy of the pairing on \(F^\times/F^{\times n}\)
  (`KTheory.hilbertNormResidue_localLaws`).
- `residueNormalizedAbsoluteValue_eq_one_of_mem_unitGroup`: integral units have absolute value
  \(1\).
- `kpRootPowerCharacter_eq_one_of_exceptional`: the root power characters of an exceptional
  character are \(|\cdot|^{j-i}\) (`kpRootPowerCharacter_exceptional`), hence trivial on integral
  units.

## The power section on integral diagonals

`apply_kpTorusPowerSection_eq_mulSingle_prod`: if every root power character of \(\omega\) is
trivial on the integral units, then for integral \(v\),
\(\omega(\text{power section of } v) = \omega(\text{power section of } (\prod_i v_i)e_0)\). Write
\(v = \prod_i v_i e_i\) and \(v_i e_i = v_i e_0 \cdot \mathrm{kpRootDiagonal}(i, 0)(v_i)\); the power
section `kpTorusPowerSection` is a homomorphism, and \(\omega\) of the power section of a root
diagonal is a root power character value.

## Central elements of the integral lift

`eq_one_of_mem_range_of_prod_eq_one`: under the same hypothesis on \(\omega\), \(\omega(z) = 1\) for
every central \(z\) in the image of \(D_0\) whose diagonal coordinates \(t\) have product \(1\).
The coordinates \(t\) are integral (`torusUnits_mem_unitGroup_of_mem_range`) and lie in the radical
of the torus commutator pairing (`mem_center_leviPreimage_iff`). Since \(\prod t_i = 1\), the
radical criterion `mem_torusRadical_iff_coordinate` and the Hilbert radical make each \(t_i\) an
\(n\)-th power \(v_i^n\) of an integral unit. The element \(z\) and the power section of \(v\) lie in
the image of \(D_0\) and have the same projection, so they are equal
(`eq_one_of_mem_range_of_projection_eq_one`). By the previous section, \(\omega(z)\) is \(\omega\)
at the power section of \((\prod v_i) e_0\), and \(\prod v_i\) is an \(n\)-th root of unity, whose
power section is \(1\).

`exists_eq_apply_prod_of_mem_range`: consequently there is a character \(\eta\) of \(F^\times\)
with \(\omega(z) = \eta(\prod_i t_i)\) for every central \(z\) in the image of \(D_0\) with
coordinates \(t\). The restriction of \(\omega\) factors through the product of the coordinates
(first isomorphism theorem), and the resulting character of a subgroup of \(F^\times\) extends to
\(F^\times\) (`CommutatorTwistModel.exists_extend_character`).

## The realization

`KPPrincipalSeriesCharacter.exists_isTameUnitSymmetric_centralCharacter`: let \(P\) be a genuine
principal series datum whose central character \(\omega\) has root power characters trivial on the
integral units. Then some datum \(P_0\) with the same splitting data and coefficient character
satisfies `P₀.centralCharacter = P.centralCharacter` and `P₀.IsTameUnitSymmetric c`.

Proof. \(\Omega_0\) is maximal commutative (`isMaximalCommutative_kpTameInducingSubgroup`), every
element of \(\Omega_0\) is a central element times some \(s(u)\) with \(u\) integral
(`exists_mem_center_mul_torusSection`), and \(s(u)\) lies in the image of \(D_0\). Put
\(\omega'(z) = \omega(z)\,\eta(\prod_i t_i(z))^{-1}\) on \(Z\); it is trivial on the central elements
of the image of \(D_0\). By `exists_unique_extension_of_central_mul` it extends to a character
\(\chi'\) of \(\Omega_0\) trivial on the image of \(D_0\). Then
\(\chi = \chi' \cdot (\eta \circ \prod_i t_i)\) restricts to \(\omega\) on \(Z\) and takes the value
\(\eta(\prod_i u_i)\) at \(s(u)\) for integral \(u\). It is continuous: its kernel contains the
kernel of \(\omega\), which is open in \(Z\) (`isOpen_ker_of_continuous_complex_character`), and
\(Z\) is open in \(\widetilde T\) (closed of finite index). The coefficient condition holds because
\(\chi\) agrees with \(\omega\) on \(Z\).

`KPPrincipalSeriesCharacter.exists_isTameUnitSymmetric_of_exceptional` is the case of an
exceptional central character (`IsKPExceptionalCharacter`).
