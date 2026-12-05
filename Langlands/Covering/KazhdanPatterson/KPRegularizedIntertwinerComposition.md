# Length-additive composition of pole-cleared genuine intertwiners

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Proposition I.2.3(a), printed p. 63, PDF p. 30) compose the standard
intertwining integrals: if \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\), then
\(I_{w_1w_2}=I_{w_1}I_{w_2}\) wherever the integrals converge. On printed
pp. 65–66 (PDF p. 33) they define the operators at all parameters by
multiplying with the product of the reciprocal Euler factors
\(L(\omega_\alpha)^{-1}\) over the roots \(\alpha>0\) with
\(w\alpha<0\). The result is polynomial in the unramified parameters.
This module proves the composition law for these pole-cleared operators,
for every unramified parameter and at the original inducing datum. No
normalizing denominators enter. The proof uses the composition of the
convergent integrals, `kpIntertwiningComposition` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof`),
the multiplicativity of the Euler-factor products, and Laurent density
from the module
`Langlands.Covering.KazhdanPatterson.KPLaurentIntertwinerFamilies`.

The families and predicates are those of the modules
`Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityStatement`
(`KPUnramifiedIntertwinerFamily`, `IsKPRegularizedIntegralFamily`,
`kpUnramifiedConvergenceChamber`, `kpIntertwiningRegularizingFactor`)
and `Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement`
(`kpUnramifiedIntertwinerAtOne`, `IsKPRegularizedIntertwinerAt`).

## Transport

- `KPPrincipalSeriesIntertwiner.castWeyl hg e I` transports an
  intertwiner \(A\to A^{g}\) along \(e:A=A'\) to one \(A'\to A'^{g}\). Like
  `KPPrincipalSeriesIntertwiner.castTarget`, it is `Eq.ndrec` kept behind
  a separate definition, so that Lean's kernel compares such terms
  through their arguments. `HasKPIntertwiningIntegral.castWeyl`: the
  standard integral formula is transported along \(e\) (proof `subst`).
  `KPPrincipalSeriesIntertwiner.castWeyl_self`: transport along
  \(A=A\) is the identity.
- `HasKPIntertwiningIntegral.castTarget_comp_of_eqNdrec` and
  `HasKPIntertwiningIntegral.castTarget_comp`: the conclusion of
  `kpIntertwiningComposition` restated with the left factor transported
  by `castTarget`, for an arbitrary proof `h₁₂` that \(g_1g_2\) lifts the
  permutation matrix of \(w_1w_2\). The statement
  `KPIntertwiningCompositionStatement` fixes one such proof. The two
  proofs are identified by `subst`, which proof irrelevance permits.
- `castTarget_smul_comp_castTarget_smul`: if \(e_T:X^{g_2}=Y\), then
  \(e_*\bigl((aI_1)\circ e_{T*}(bI_2)\bigr)=ab\,\bigl(m_*(e_T^{-1})_*I_1\bigr)\circ I_2\),
  where \(m\) is `KPPrincipalSeriesCharacter.weylTwist_mul`. The proof
  substitutes \(e_T\), identifies the two proofs of the product relation
  and compares values.
- `eqNdrec_castTarget_comp_castTarget`: the analogous identity for the
  `Eq.ndrec` transports of `kpUnramifiedIntertwinerAtOne`, which move the
  source as well. It is used at the parameter \(z=1\).

## Root characters, chambers and regularizing factors

Let \(P_z\) be the unramified twist and \(P^{g}\) the Weyl pullback.
Write \(\tilde z=z\circ w_2^{-1}\), so that
\((P_z)^{g_2}=(P^{g_2})_{\tilde z}\)
(`KPPrincipalSeriesCharacter.unramifiedTwist_weylTwist`, module
`Langlands.Covering.KazhdanPatterson.KPUnramifiedWeylTwist`).

- `kpUnramifiedRootCharacters_weylTwist_apply`: the root characters of
  \(P^{g}\) at \(z\circ w^{-1}\) are those of \(P\) at \(z\), at the
  roots permuted by \(w^{-1}\). The proof uses the central character and
  root-power character of a Weyl pullback
  (`KPPrincipalSeriesCharacter.centralCharacter_weylTwist`,
  `kpRootPowerCharacter_weylTwist`).
- For length-additive \(w_1w_2\), the inversion set of \(w_1w_2\) is that
  of \(w_2\) together with the image of that of \(w_1\) under
  \(w_2^{-1}\), disjointly (`permutationInversions_mul_of_length_additive`,
  module `Langlands.Group.GL.PermutationInversionComposition`).
  Therefore the convergence chamber of \(w_1w_2\) at \(P\) lies in that of
  \(w_2\) at \(P\) (`mem_kpUnramifiedConvergenceChamber_right`). Its image
  under \(z\mapsto\tilde z\) lies in that of \(w_1\) at \(P^{g_2}\)
  (`mem_kpUnramifiedConvergenceChamber_left`).
- `kpIntertwiningRegularizingFactor_mul`: the regularizing factor of
  \(w_1w_2\) at \(z\) is the factor of \(w_2\) at \(z\) times the factor of
  \(w_1\) for \(P^{g_2}\) at \(\tilde z\), by the same decomposition of the
  inversion set (`prod_permutationInversions_mul_of_length_additive`).

## Composition of regularized families

- `kpUnramifiedIntertwinerFamilyComp R₁ R₂`: the family
  \(z\mapsto R_1(\tilde z)\circ R_2(z)\), with the targets transported
  along \(P_z^{g_2}=(P^{g_2})_{\tilde z}\) and
  \(((P^{g_2})_{\tilde z})^{g_1}=(P_z)^{g_1g_2}\)
  (`KPPrincipalSeriesCharacter.unramifiedTwist_weylTwist_weylTwist`).
- `isKPLaurentIntertwinerFamily_kpUnramifiedIntertwinerFamilyComp`: the
  composite of two Laurent families is a Laurent family, by
  `IsKPLaurentIntertwinerFamily.comp` with the permutation \(w_2^{-1}\)
  and `IsKPLaurentIntertwinerFamily.castTarget`.
- `IsKPRegularizedIntegralFamily.comp_of_length_add`: if
  \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\) and \(R_2\), \(R_1\), \(R_{12}\) are
  regularized families for \((P,g_2)\), \((P^{g_2},g_1)\), \((P,g_1g_2)\)
  with the normalized Haar measures of `IsKPIntertwiningHaarMeasure`,
  then \(R_{12}\) is the composite family. Both sides are Laurent
  families (a regularized family is Laurent by its first clause), so by
  `IsKPLaurentIntertwinerFamily.eq_of_eqOn` it suffices to compare them
  on the convergence chamber of \(w_1w_2\), which is open and nonempty
  (`isOpen_kpUnramifiedConvergenceChamber`,
  `kpUnramifiedConvergenceChamber_nonempty`). For \(z\) in the chamber,
  \(z\) and \(\tilde z\) lie in the chambers of \(w_2\) and \(w_1\). So
  \(R_2(z)\) and \(R_1(\tilde z)\) are their regularizing factors times
  operators \(I_2,I_1\) given by convergent integrals. Composing the
  integrals (`HasKPIntertwiningIntegral.castTarget_comp`, with \(I_1\)
  transported by `castWeyl`) and using uniqueness of the integral
  operator (`HasKPIntertwiningIntegral.unique`), \(R_{12}(z)\) is the
  factor of \(w_1w_2\) times \(I_1\circ I_2\). The factor splits by
  `kpIntertwiningRegularizingFactor_mul`, and
  `castTarget_smul_comp_castTarget_smul` concludes.
- `kpUnramifiedIntertwinerAtOne_kpUnramifiedIntertwinerFamilyComp`: at
  the original datum, the composite family is the composite of the two
  families at their original data, with the left one transported along
  `weylTwist_mul`. At \(z=1\) the transported parameter \(\tilde z\) is
  \(1\) (`eqRec_apply_eq_kpUnramifiedIntertwinerAtOne`), and
  `eqNdrec_castTarget_comp_castTarget` concludes.
- `IsKPRegularizedIntertwinerAt.comp_of_length_add`: if
  \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\) and \(J_2\), \(J_1\), \(J_{12}\) are
  pole-cleared operators at \((P,g_2)\), \((P^{g_2},g_1)\), \((P,g_1g_2)\)
  in the sense of `IsKPRegularizedIntertwinerAt`, then
  \[
  J_{12}=m_*J_1\circ J_2 ,
  \]
  with \(m\) the transport along
  `KPPrincipalSeriesCharacter.weylTwist_mul`. The proof chooses the
  families realizing the three operators and combines the two previous
  results.
