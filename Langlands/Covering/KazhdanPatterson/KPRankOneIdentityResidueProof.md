# Proof of Kazhdan–Patterson Lemma I.2.5 with the corrected scalar

This module proves `KPRankOneIdentityResidueStatement`
(`kpRankOneIdentityResidue`). The statement is Lemma I.2.5 of Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2,
pp. 64–66, PDF pp. 31–33), together with the residue expansion in its proof
and the full finite sum as the composition scalar. Most of the work is done
in four modules:

- `Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts`: power lifts of
  root matrices, the rank-one Gauss decomposition and the scaling of the
  diagonal lifts \(\gamma_\xi\);
- `Langlands.Covering.KazhdanPatterson.KPRankOneComparison`: equal central
  characters, the choice of \(x\), finiteness of
  \((S\cap S')\backslash S\) and the comparison operator \(A\) with its
  formula;
- `Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit`: the abstract
  residue limit on the local field and the measure of
  \(\mathcal O^{\times n}\);
- `Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion`: the
  residue expansion of the pole-cleared simple intertwiner \(J\).

This module adds the computation of \(A\circ J\) and the assembly.
Notation: \(S\) is the inducing subgroup of \(P\), \(Q\) the Weyl
transport, \(L=S\cap S'\) viewed inside \(S\), \(\omega_P\) the inducing
character, \(\delta^{1/2}\) the half modulus `kpTorusHalfModulus`,
\(\gamma_\xi\) the diagonal lift `kpSimpleResidueTorusLift σ hn g i hg ξ`,
and \(b_\xi=\gamma_\xi\gamma_x^{-1}\).

## Character sums

Three lemmas about finite sums of complex characters, for any group.

- `sum_character_leftQuotient_eq_zero`: a character trivial on \(L\) but not
  on \(G\) sums to \(0\) over the canonical representatives of
  \(L\backslash G\). If \(\chi(y_0)\ne1\), right translation by \(y_0\)
  permutes the cosets. The sum is therefore multiplied by \(\chi(y_0)\),
  because representatives of the same coset differ by an element of \(L\).
- `sum_character_quotient_eq_zero`: a character of \(L\) trivial on a
  normal subgroup \(Z\) but not on \(L\) sums to \(0\) over the
  representatives of the finite group \(L/Z\). It descends to \(L/Z\), and
  Mathlib's `sum_hom_units_eq_zero` applies.
- `sum_sum_character`: hence the double sum of \(\chi(lq)\) over
  \(l\in L/Z\) and \(q\in L\backslash G\) is \(|L/Z|\,|L\backslash G|\) if
  \(\chi\) is trivial and \(0\) otherwise.

## The commutator character

`commutatorCharacter H c P b` is the character
\(y\mapsto\varepsilon(\langle t_b,t_y\rangle)\) of \(S\). Here
\(\langle\cdot,\cdot\rangle\) is the commutator pairing
`torusCommutatorPairing H c` of the diagonal coordinates, so that
\(byb^{-1}=\iota(\langle t_b,t_y\rangle)\,y\) (`mul_mul_inv_eq_inl_mul`).

- `commutatorCharacter_eq_one_iff`: its value at \(y\) is \(1\) exactly when
  \(b\) and \(y\) commute, since \(\varepsilon\) and the coefficient
  inclusion are injective.
- `commutatorCharacter_eq_one_iff_mem`: it is trivial exactly when
  \(b\in S\). \(S\) is maximal commutative, so it equals its own
  centralizer (`isMaximalCommutative_iff_centralizer_eq`).
- `commutatorCharacter_center`: it is trivial on central elements.
- `scalarValue_mul_mul`: for \(y\in S\),
  \(f(byw)=\chi_b(y)\,\omega_P(y)\,\delta^{1/2}(y)\,f(bw)\). Indeed
  \(byw=(byb^{-1})\,bw\), where \(byb^{-1}\in S\) has character value
  \(\varepsilon(\langle t_b,t_y\rangle)\omega_P(y)\) (genuineness) and half
  modulus \(\delta^{1/2}(y)\).

## The composition

- `centerInter P Q` is the subgroup of elements of \(L\) that are central
  in the covered torus. It is normal, and \(L\) modulo it is finite
  (`finite_quotient_centerInter`), because the covered torus is finite
  modulo its centre (`finite_quotient_center_leviPreimage_singletons`).
- `kpTorusHalfModulus_mul_inv_kpSimpleResidueTorusLift`:
  \(|\xi|\,\delta^{1/2}(b_\xi)=|x|\). The element \(b_\xi\) projects to the
  coroot of the simple root at \(x\xi^{-1}\), whose modulus is
  \(|x\xi^{-1}|^2\) (`kpTorusModulus_of_kpRootDiagonal`).
- `residueAbs_mul_scalarValue_of_mem`: if \(b_\xi\in S\) then
  \(|\xi|f(b_\xi z)=|x|\,\omega_P(b_\xi)\,f(z)\).
- `comparisonIntertwiner_comp`: if
  \(J f(z)=\kappa'\sum_{\xi\in R}|\xi|f(\gamma_\xi z)\), then the
  comparison operator for \(\gamma_x\) with constant \(C\), composed with
  \(J\), is the scalar
  \[
  C\,\delta^{1/2}(\gamma_x)\,\kappa'\,|L\backslash S|\,|x|
  \sum_{\xi\in R,\ b_\xi\in S}\omega_P(b_\xi).
  \]
  The individual residue terms are not invariant under \(L\), so the sum
  over \(L\backslash S\) of a single term depends on the representatives.
  The proof avoids this. The formula `scalarValue_comparisonIntertwiner`
  holds for every system of representatives, so it is applied to the
  systems \(q\mapsto l\,q_{\mathrm{out}}\), one for each \(l\) in \(L\)
  modulo its central elements, and these \(|L/Z|\) equal values are summed.
  Substituting the expansion of \(J\) and `scalarValue_mul_mul`, each
  residue term becomes \(|\xi|f(b_\xi z)\) times the double sum of the
  commutator character of \(b_\xi\) over the pairs \((l,q)\)
  (`sum_mul_sum_sum_eq`). By `sum_sum_character` that sum is
  \(|L/Z|\,|L\backslash S|\) if \(b_\xi\in S\) and \(0\) otherwise. The
  surviving terms are evaluated by `residueAbs_mul_scalarValue_of_mem`.
  This route reaches the same scalar as the averaging over
  \(Z\backslash S\) described in the statement's documentation, but it
  never compares sums over \((S\cap S')\backslash S\) and \(Z\backslash S\).

## Assembly

- `kpInverseTateFactor_kpAbsoluteValueCharacter`:
  \(E(|\cdot|)=1-|\varpi|\), since the absolute value is trivial on units.
- `measureReal_unitPowerSet_eq_mul`: \(\mu_F(\mathcal O^{\times n})=
  E(|\cdot|)\,\kappa\) with \(\kappa=m\,n^{-1}|n|\), by
  `measureReal_unitPowerSet`.
- `kpRankOneIdentityResidueAtCover`: for a skew pairing whose radical is
  \(F^{\times n}\), and a field with \(n\) distinct \(n\)-th roots of unity,
  `KPRankOneIdentityResidueAtCover` holds. The central characters agree by
  `centralCharacter_weylTwist_simpleSwap`. The coset space is finite by
  `finite_leftQuotient_comap`, and \(x\) is given by
  `exists_conjDefect_eq_one`. For \(A_0>0\), \(A\) is the comparison
  operator with
  \(C=(A_0/N)\,|x|^{-1}\,\delta^{1/2}(\gamma_x)^{-1}\), so its formula is
  `scalarValue_comparisonIntertwiner`. The residue expansion of \(J\) is
  `scalarValue_regularizedIntertwiner_simpleSwap` combined with
  `measureReal_unitPowerSet_eq_mul`. The composition is
  `comparisonIntertwiner_comp` with \(\kappa'=E(|\cdot|)\kappa\), whose
  scalar reduces to \(E(|\cdot|)\,\kappa\,A_0\sum_{b_\xi\in S}\omega_P(b_\xi)\).
- `kpRankOneIdentityResidue`: for the arithmetic Hilbert symbol or its
  inverse, the skew law and the radical are `kpHilbertPairing_skew` and
  `kpHilbertPairing_radical`. A primitive \(n\)-th root of unity gives
  \(n\) roots of unity (Mathlib's `IsPrimitiveRoot.card_rootsOfUnity`).
