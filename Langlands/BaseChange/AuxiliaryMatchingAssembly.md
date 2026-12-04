# Matching orbital integrals from rigid conjugacy

This module isolates the orbital-integral computation behind Henniart–Herb,
*Automorphic induction for GL(n)*, Appendix A.2–A.3 (printed pp. 186–189),
from the construction of the support and the inducing data. Write
\(G=\mathrm{GL}_{md}(F)\), \(H=\mathrm{GL}_m(E)\) and
\(\iota=\) `restrictionEmbedding b m`. The Galois group of \(E/F\) acts on
\(H\) entrywise (`entrywiseAut`).

*The source.* Henniart–Herb restrict a supercuspidal coefficient on \(G\)
to the set \(S=\zeta\,U_{E'}(1+\varpi^a\operatorname{End}_{O_F}(O_{E'}))\)
printed in A.2 (p. 186), where \(E'\) is the unramified extension of \(F\)
of degree \(n=md\). On \(H\), the function displayed in A.2 is the
corresponding coefficient cut off by the union
\(\bigcup_\sigma\sigma(S\cap H)\) of the Galois windows, the cutoff standing
outside any sum; a termwise condition \(\sigma h\in S\cap H\) appears in the
character-orthogonality computation of A.3 (printed p. 189). Their
orbital-integral calculation in A.2 (p. 187) uses rigidity in the form of
their Lemma 2 (proved in A.5, p. 189): if \(\gamma\in S\cap H\) and
\(g\gamma g^{-1}\in S\), then \(g\in K_\theta=E'^\times(1+\varpi^a
\operatorname{End}_{O_F}(O_{E'}))\). For the printed set this conclusion
fails when \(n\ge2\). Take \(\gamma=\zeta\) and \(g\) the Frobenius
automorphism of \(E'/F\), an element of \(\mathrm{GL}_{O_F}(O_{E'})\). Then
\(g\zeta g^{-1}\) is multiplication by the Galois conjugate of \(\zeta\),
which lies in \(\zeta U_{E'}\subseteq S\). But the reduction of \(g\) is the
Frobenius of \(k_{E'}\), which fixes \(1\) and is not the identity, so it is
not multiplication by an element of \(k_{E'}^\times\). Every element of
\(K_\theta\cap \mathrm{GL}_{O_F}(O_{E'})\) reduces to such a multiplication,
so \(g\notin K_\theta\).

*The construction implemented here.* The support on \(G\) is the
scalar-congruence window \(\zeta F^\times K_a\) (`testSet` of
`Langlands.BaseChange.AuxiliaryGroupTest`, conjugated by a change of basis in
`Langlands.BaseChange.AuxiliaryMatchingCore`). Rigidity is proved for this
window in `Langlands.BaseChange.AuxiliaryLocalRigidity` (`rigid_supportSet`),
and it enters this module as the field `rigid` of `AuxiliaryMatchingInput`.
The function on \(H\) is a sum over the Galois group of translates
\(f_1\circ\tau\), weighted by \(\mu_H(K_\tau)^{-1}\). Here \(f_1\) is cut
off by the preimage \(\iota^{-1}(S)\), the window of the single summand, and
the summand \(f_1\circ\tau\) by its Galois translate
\(\tau^{-1}(\iota^{-1}(S))\). So the support of the sum lies in the union
of the Galois translates of \(\iota^{-1}(S)\). The orbital integral of each
summand is computed separately. Let \(r\) be the number of Galois elements
\(\tau\) for which the \(H\)-conjugacy class of \(\gamma\) meets the window
\(\tau^{-1}(\iota^{-1}(S))\). For every \(\gamma\) whose class meets at
least one of the windows, this count equals `baseSet.card` (`card_classSet`),
so a single normalizing factor \(1/r\) with \(r\) = `baseSet.card` gives the
matching. A class disjoint from all the windows meets none of them, and no
summand contributes to its orbital integral. This module proves the resulting matching identity and
nonvanishing from explicit hypotheses. The proofs are internal: they apply
`orbitalIntegral_eq_of_rigid` and `weightedOrbitalIntegral_eq_of_rigid` of
the module `Langlands.TraceFormula.RigidOrbitalIntegral` to each summand and
compare the resulting quotient masses.

## Scalars

`fieldScalar m` is the scalar embedding of \(F^\times\) in \(H\), the same map
as `GeneralLinear.scalar.comp (Units.map (algebraMap F E).toMonoidHom)`.
`restrictionEmbedding_fieldScalar` shows that \(\iota\) sends it to the scalar
matrices of \(G\), and `entrywiseAut_fieldScalar` that the Galois action fixes
it. Scalars lie in every centralizer (`fieldScalar_mem_glCentralizer`,
`glScalar_mem_glCentralizer`).

## The input structure

`AuxiliaryMatchingInput m b κ` records:

* a set `S ⊆ G` and a compact open subgroup `J` of \(G\);
* matrices `galoisMatrix τ` \(=s_\tau\in G\) with
  \(\iota(\tau x)=s_\tau\,\iota(x)\,s_\tau^{-1}\) for all \(x\in H\);
* triviality of \(\kappa\circ\det\) at every \(s_\tau\), on \(\iota(H)\) and
  on \(J\);
* rigidity: if \(x\in S\) and \(g^{-1}xg\in S\) then \(g=z k\) with \(z\) a
  scalar in \(F^\times\) and \(k\in J\);
* stability of \(S\) under conjugation by \(J\);
* continuity of \(\iota\) and of each Galois action, and compactness of
  \(K_\tau=\{h\in H\mid \iota(\tau h)\in J\}\).

`galoisSubgroup τ` is \(K_\tau\) as an open subgroup of \(H\). By
`restriction_entrywiseAut_conj`,
\(\iota(\tau(y^{-1}\gamma y))=x^{-1}\iota(\gamma)x\) with
\(x=\iota(y)s_\tau^{-1}\). `conj_mem_iff` states that for \(x\in S\), the
conjugate \(g^{-1}xg\) lies in \(S\) exactly when \(g\in F^\times J\).

## Counting Galois summands

For \(\gamma\in H\), `classSet γ` is the set of \(\tau\) such that
\(\iota(\tau(y^{-1}\gamma y))\in S\) for some \(y\in H\). `baseSet` is the set
of \(\tau\) such that \(\iota(w)s_\tau^{-1}\in F^\times J\) for some \(w\).

* `classSet_eq_baseSet`: if \(\iota(\gamma)\in S\), the two sets coincide, by
  `conj_mem_iff`.
* `mem_classSet_iff_of_conj`: for \(\gamma_0=\tau_0(h_0^{-1}\gamma h_0)\),
  \(\tau\) lies in the class set of \(\gamma\) exactly when
  \(\tau\tau_0^{-1}\) lies in the class set of \(\gamma_0\). This uses that the
  entrywise action is an action of the Galois group (`entrywiseAut_mul_apply`).
* `card_classSet`: if \(\iota(\gamma_0)\in S\), the class set of \(\gamma\) has
  the cardinality \(r\) of the base set; `baseSet_card_pos` gives \(r>0\).

## The test on H and its orbital integrals

For a Haar measure \(\mu_H\) and \(f_1:H\to\mathbf C\),
`galoisSum μH f₁` is
\(h\mapsto\sum_\tau \mu_H(K_\tau)^{-1}f_1(\tau h)\), with the measure converted
by `toReal`. Let \(\varphi\) vanish off \(S\) and satisfy
\(\varphi(k^{-1}xk)=\varphi(x)\) for \(k\in J\), and put
\(f_1=A\cdot\Delta\cdot(\varphi\circ\iota)\).

Fix \(\gamma\), \(\tau_0\), \(h_0\) with
\(\gamma_0=\tau_0(h_0^{-1}\gamma h_0)\) and \(\iota(\gamma_0)\in S\), and assume
\(\Delta(\tau(y^{-1}\gamma y))=\Delta(\gamma)\) whenever
\(\iota(\tau(y^{-1}\gamma y))\in S\). Let
\(V=\{t\in H_\gamma\mid \iota(\tau_0(h_0^{-1}th_0))\in J\}\).

* `orbitalIntegral_term`: the orbit integrand of \(f_1\circ\tau\) is integrable,
  and \(\mu_H(K_\tau)^{-1}\) times its orbital integral is
  \(A\,\Delta(\gamma)\,\varphi(\iota\gamma_0)/\mu_T(V)\) if \(\tau\) is in the class
  set of \(\gamma\), and \(0\) otherwise. For \(\tau\) in the class set with
  witness \(y\), rigidity shows that the conjugators \(w\) with
  \(\iota(\tau(w^{-1}\gamma w))\in S\) form the double coset
  \(H_\gamma\,y\,K_\tau\), and that
  \(\{t\mid y^{-1}ty\in K_\tau\}=V\).
* `orbitalIntegral_galoisSum`: the orbital integral of the Galois sum at
  \(\gamma\) is \(r\,A\,\Delta(\gamma)\,\varphi(\iota\gamma_0)/\mu_T(V)\).
* `orbitalIntegral_galoisSum_ne_zero`: if \(\iota(\gamma_0)\in S\) and
  \(A\), \(\Delta(\gamma_0)\), \(\varphi(\iota\gamma_0)\) are nonzero, the
  orbital integral at \(\gamma_0\) is nonzero. Here \(V\) is open, contains
  \(1\), and is compact because the centralizer is closed and \(K_\tau\) for
  \(\tau=1\) is compact.

## The κ-orbital integral on G and matching

* `kappaOrbitalIntegral_eq`: if \(\kappa\circ\det\) is trivial on the
  centralizer of \(\iota(\gamma)\), then the `kappaOrbitalIntegral` of
  \(\varphi\) at \(\iota(\gamma)\) equals
  \(\varphi(\iota\gamma_0)\,\mu_G(J)/\mu_T(\{t\mid g_1^{-1}tg_1\in J\})\) with
  \(g_1=\iota(h_0)s_{\tau_0}^{-1}\). The weight \(\kappa(\det g_1)\) is \(1\).
* `measure_stabilizer_eq`: if the centralizer measures have the same image in
  \(G\), as in `KappaMatchAt`, then \(\mu_{T_H}(V)\) equals the measure on the
  centralizer in \(G\) of \(\{t\mid g_1^{-1}tg_1\in J\}\).
* `auxiliaryTest σ₀ e₀ μG μH φ` is the Galois sum of
  \(f_1=(\mu_G(J)/r)\,\Delta\,(\varphi\circ\iota)\), with \(\Delta\) the transfer
  factor `inductionTransferFactor b κ σ₀ e₀`.
* `kappaMatchAt_auxiliaryTest`: `KappaMatchAt` holds at \(\gamma\) for
  \(\varphi\) and `auxiliaryTest`, under the following assumptions:
  \(\kappa\circ\det\) is trivial on the centralizer of \(\iota(\gamma)\); if
  \(\iota(\gamma)\) is \(G\)-conjugate into \(S\), some \(\iota(\tau_0(h_0^{-1}\gamma h_0))\)
  lies in \(S\) (a form of Lemma 1 of Henniart–Herb, A.2, printed p. 187,
  proved in A.4, printed p. 189); and the transfer factor takes the value
  \(\Delta(\gamma)\) at every \(\tau(y^{-1}\gamma y)\) with image in \(S\). If no
  conjugate of \(\iota(\gamma)\) meets \(S\), both sides vanish. Otherwise the
  two formulas above agree, since \(r\cdot\mu_G(J)/r=\mu_G(J)\).

The Haar measures on the centralizers are regular because the centralizers
are closed subgroups of second-countable locally compact groups
(`Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`).
