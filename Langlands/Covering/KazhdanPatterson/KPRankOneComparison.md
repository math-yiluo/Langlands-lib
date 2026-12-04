# Change of inducing data for a simple reflection with trivial root character

This module carries out the algebraic part of the proof of Lemma I.2.5 of
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, pp. 64–66, PDF pp. 31–33): the equality of central characters, the
choice of the element \(x\) on p. 65, the finiteness of the coset space and
the finite comparison operator \(A\) between two principal series.

Notation. \(\widetilde T\) is the covered diagonal torus
`leviPreimage (singletons (s + 1)) σ` of the cover \(\widetilde G\) of
\(\mathrm{GL}_{s+1}(F)\) given by a central cocycle \(\sigma\) with values in
\(\mu_n(F)\). A genuine inducing datum \(P\) (`KPPrincipalSeriesCharacter`)
consists of a maximal commutative subgroup \(S\subseteq\widetilde T\) and a
genuine character \(\omega_P\) of \(S\). For a simple reflection \(s_i\) and a
lift \(g\) of its permutation matrix, \(Q=\)`P.weylTwist hg` is the
transported datum, with subgroup \(S'=\{m: g^{-1}mg\in S\}\) and character
\(\omega_Q(m)=\omega_P(g^{-1}mg)\). Write \(L=S\cap S'\), viewed inside \(S\)
as `Q.subgroup.comap P.subgroup.subtype`, and \(a=i\), \(b=i+1\) for the two
positions of the simple root. The diagonal lifts
\(\gamma_x\) (`kpSimpleResidueTorusLift σ hn g i hg x`) are defined in the
module `Langlands.Covering.KazhdanPatterson.KPRankOneIdentityResidueStatement`;
their diagonal coordinates are \(-x^{-1}\) at \(a\), \(x\) at \(b\) and \(1\)
elsewhere (`torusUnits_kpSimpleResidueTorusLift`).

## Duality on \(F^\times/F^{\times n}\)

- `exists_character_comp_eq_of_ker_le`: a complex character \(\chi\) of a
  group \(L\) that vanishes on the kernel of a homomorphism
  \(\rho:L\to G\) to a finite commutative group equals \(c\circ\rho\) for a
  character \(c\) of \(G\). The proof factors \(\chi\) through
  \(L/\ker\rho\cong\rho(L)\) and extends from \(\rho(L)\) to \(G\) with
  Mathlib's `MonoidHom.domRestrict_surjective` (\(\mathbb C\) has enough roots
  of unity).
- `exists_pairing_eq_character`: if the left radical of a pairing
  \(H:F^\times\times F^\times\to\mu_n(F)\) is \(F^{\times n}\), the quotient
  \(F^\times/F^{\times n}\) is finite and \(\varepsilon\) is a faithful
  character of \(\mu_n(F)\), then every complex character of
  \(F^\times/F^{\times n}\) is \(\xi\mapsto\varepsilon(H(x,\xi))\) for some
  \(x\). The map \(x\mapsto\varepsilon\circ H(x,\cdot)\) from
  \(F^\times/F^{\times n}\) to its character group is injective by the
  radical condition, and both sides have the same finite cardinality
  (Mathlib's `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`), so it is
  bijective.

## The covered torus

- `projection_eq_diagonalUnits_torusUnits`, `torusUnits_eq_of_projection_eq`:
  an element of \(\widetilde T\) lies over the diagonal matrix of its
  coordinates `torusUnits σ y`, and those coordinates are determined by the
  projection.
- `mul_mul_inv_eq_inl_mul`: when \(\sigma\) restricted to the diagonal is
  `torusPairing H c`, conjugation in \(\widetilde T\) is
  \(mlm^{-1}=\iota\bigl(\langle t_m,t_l\rangle\bigr)\,l\), with
  \(\langle\cdot,\cdot\rangle\) the commutator pairing
  `torusCommutatorPairing H c` of the coordinates
  (`CentralTwoCocycle.commutator_of_commute`).
- `conj_mem_of_isMaximalCommutative`: a maximal commutative subgroup of
  \(\widetilde T\) is normal in \(\widetilde T\), since commutators are
  central and a maximal commutative subgroup contains the centre.
- `kpSimpleRootClass σ i : T̃ →* F^×/F^{×n}`, the class of
  \(t_b/t_a\).
- `torusCommutatorPairing_kpRootDiagonal`: for a skew-symmetric \(H\), the
  commutator pairing of the root cocharacter value
  \(\operatorname{diag}(\dots,x,\dots,x^{-1},\dots)\) (`kpRootDiagonal a b x`)
  with \(u\) is \(H(x,u_b/u_a)\).

## Root lifts under the simple reflection

`inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap`:
\(g^{-1}\tilde u_{ba}(t)g=\tilde u_{ab}(t)\);
`commute_kpTransvectionPowerLift_of_eq`: a lift of a diagonal matrix with
equal entries at \(i\) and \(j\) commutes with the power lifts
\(\tilde u_{ij}(t)\). Both follow from the conjugation lemmas of the module
`Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts`.

## Equal central characters and finiteness

- `centralCharacter_weylTwist_simpleSwap` (part 1 of the lemma): if the
  simple-root power character `kpRootPowerCharacter … P.centralCharacter a b`
  is trivial, then \(Q\) and \(P\) have the same central character. By the
  Library criterion `kpWeylTwist_eq_self_iff`, it suffices that the
  coordinate power characters at \(a\) and \(b\) agree, which is the
  triviality of their quotient (`kpRootPowerCharacter_apply_eq_div`).
- `finite_leftQuotient_comap`: the coset space \(L\backslash S\) is finite,
  because \(L\) contains the centre of \(\widetilde T\), which has finite
  index (`finite_quotient_center_leviPreimage_singletons`).

## The choice of \(x\)

For \(\gamma\in\widetilde T\), conjugation \(l\mapsto\gamma^{-1}l\gamma\)
maps \(L\) into \(S'\) (`conjToSubgroup`), and the defect
\[
D_\gamma(l)=\omega_Q(\gamma^{-1}l\gamma)/\omega_P(l)\qquad(l\in L)
\]
is a character of \(L\) (`conjDefect`). The operator \(A\) below is defined
when \(D_{\gamma_x}=1\).

- `conjDefect_mul`: \(D_{\gamma m}(l)=D_\gamma(l)\,
  \varepsilon\bigl(\langle t_m^{-1},t_l\rangle\bigr)\), from
  `mul_mul_inv_eq_inl_mul` and the genuineness of \(\omega_Q\)
  (`character_eq_coefficient_mul`).
- `conjDefect_kpSimpleResidueTorusLift`: since \(\gamma_1^{-1}\gamma_x\) has
  inverse coordinates `kpRootDiagonal a b x`,
  \(D_{\gamma_x}(l)=D_{\gamma_1}(l)\,\varepsilon\bigl(H(x,t_b/t_a)\bigr)\).
- `conjDefect_one_eq_one_of_eq`: if \(l\) has equal coordinates at \(a\) and
  \(b\), then \(D_{\gamma_1}(l)=1\). Indeed
  \(\gamma_1g=\tilde u_{ba}(1)\tilde u_{ab}(-1)\tilde u_{ba}(1)\) commutes
  with \(l\), so \(g^{-1}\gamma_1^{-1}l\gamma_1g=l\).
- `conjDefect_one_eq_one_of_kpSimpleRootClass`: if the simple-root power
  character is trivial, \(D_{\gamma_1}\) vanishes on the kernel of the
  simple-root class. For \(t_b/t_a=v^n\), multiply \(l\) by the central
  element \(E=\)`kpTorusPowerSection … (Pi.mulSingle a v)`, which lies in
  \(L\), has \(D_{\gamma_1}(E)=1\) by the equality of central characters, and
  makes the two coordinates equal.
- `exists_conjDefect_eq_one` (the condition \(c(\xi)=\varepsilon(x,\xi)\) of
  p. 65): if \(H\) is skew-symmetric with left radical \(F^{\times n}\) and
  the simple-root power character is trivial, there is \(x\in F^\times\) with
  \(D_{\gamma_x}=1\). By the two duality lemmas, \(D_{\gamma_1}=c\circ\)
  (simple-root class) for a character \(c\) of \(F^\times/F^{\times n}\), and
  \(c^{-1}=\varepsilon(H(x,\cdot))\) for some \(x\).

## The comparison operator

`inducedScalar_levi_mul` (for any closed semidirect triple \(T\) with Levi
\(M\)): a function \(f\) in the normalized induction of the induced
representation of a character \(\omega\) of \(\Omega\le M\) satisfies
\(f(mx)(1)=\delta^{1/2}(m)\,f(x)(m)\), the special case of the Library lemma
`inducedTorusValue_mul`. `scalarValue_torus_mul` is its instance for the
principal series of \(P\), with the half modulus `kpTorusHalfModulus σ D hn`.

In the namespace `KPPrincipalSeriesCharacter`, for \(\gamma\in\widetilde T\)
with \(D_\gamma=1\) and a complex constant \(C\):

- `comparisonSummand P γ φ t y` \(=\omega_P(y)^{-1}\varphi(\gamma^{-1}yt)\)
  for \(y\in S\). If \(\varphi\) is \(\omega_Q\)-covariant on \(S'\), it is
  invariant under left translation of \(y\) by \(L\)
  (`comparisonSummand_mul_left`, which uses \(D_\gamma=1\)), so it descends
  to \(L\backslash S\) (`comparisonSummand_eq_of_rel`).
- `comparisonValue P Q γ φ t` \(=\sum_{q\in L\backslash S}
  \omega_P(y_q)^{-1}\varphi(\gamma^{-1}y_qt)\), with \(y_q\) the
  representative `q.out`. `comparisonValue_eq_sum` shows that any family of
  representatives gives the same value. It is \(\omega_P\)-covariant
  (`comparisonValue_mul`, reindexing \(L\backslash S\) by right
  multiplication), additive, homogeneous and compatible with right
  translation of \(\varphi\).
- `comparisonCoind`: \(\varphi\mapsto(t\mapsto C\cdot
  \texttt{comparisonValue}(\varphi)(t))\), an intertwining map from the
  \(\omega_Q\)-covariant functions on \(\widetilde T\) to the
  \(\omega_P\)-covariant ones.
- `comparisonIntertwiner P Q γ hn hγ C : KPPrincipalSeriesIntertwiner hn Q P`
  is the normalized induction from \(\widetilde T\) to \(\widetilde G\)
  (`kpNormalizedInduction`) applied to the smooth part of `comparisonCoind`.
  Its scalar values are
  \(C\cdot\texttt{comparisonValue}(f(z))(1)\) by definition
  (`scalarValue_comparisonIntertwiner_eq`).
- `scalarValue_comparisonIntertwiner`: for any representatives \(y_q\) of
  \(L\backslash S\),
  \[
  (Af)(z)=C\,\delta^{1/2}(\gamma)\sum_{q\in L\backslash S}
  \bigl(\omega_P(y_q)\,\delta^{1/2}(y_q)\bigr)^{-1}\,
  f(\gamma^{-1}y_qz),
  \]
  where \(f(\cdot)\) on the right denotes scalar values
  (`Q.scalarValue hn f`). Each summand
  \(\omega_P(y_q)^{-1}f(z)(\gamma^{-1}y_q)\) is rewritten with
  `scalarValue_torus_mul` at \(m=\gamma^{-1}y_q\) and
  \(\delta^{1/2}(\gamma^{-1}y_q)=\delta^{1/2}(\gamma)^{-1}\delta^{1/2}(y_q)\).
  With \(C=(A_0/N)\,|x|^{-1}\delta^{1/2}(\gamma_x)^{-1}\), \(N=|L\backslash S|\),
  this is the finite average of p. 65.
