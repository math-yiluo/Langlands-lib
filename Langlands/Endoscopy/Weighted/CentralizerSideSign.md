# The sign of the height pairing at a regular cocharacter

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, p. 142, following Arthur, *The characters of discrete
series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6: for the
Iwasawa height \(H_S\) along a chamber \(S\) and a point \(n\) of the
unipotent radical \(N(S')\) of another chamber, \(H_S(n)\) pairs nonpositively
with the sum of the positive roots of \(S\).

## Setting

The module works on one side of the descent: twisted height data
`D : TwistedHeightData B U M R (Rr.subtorusSpace V.f)` over the space of a
Levi torus `V : LeviTorus Rr m δ.hom θV` of a Levi subgroup \(m:M\to G\) of a
connected reductive group \(G\), with these hypotheses: `δ` restricts to
`δM` on \(M\) and induces `D.θ`, `D.embedM` is the map on rational points of
\(m\), the pairing of `D` is realized by `V` (`RealizesPairing`), the chamber
subgroups `D.N` are the rational points of the dynamic unipotent subgroups
(`RealizesUnipotent`), and the hyperspecial subgroup `U.K` is in integral
adjoint position (`Dynamic.AdjointIntegralPosition`) with the cocharacter
\(i\circ f\circ\nu\) for every cocharacter \(\nu\) of the Levi torus.

Let \(\tau\) be a regular cocharacter of the Levi torus whose chamber
`posSet R (Rr.vector (τ ≫ V.f))` is \(S\), and \(d\in E\) a vector with
\(\langle d,\nu\rangle=\langle\sum_{\langle\alpha,\tau\rangle>0}\dim\mathfrak
g_\alpha\cdot\alpha,\ \nu\rangle\) for every cocharacter \(\nu\) of
\(A_0\), the sum running over the weights \(\alpha\) of \(A_0\) on
\(\mathrm{Lie}\,G\).

## Main results

`TwistedHeightData.inner_height_nonpos_of_regular`: for every chamber \(S'\)
and every \(n\in N(S')\), \(\langle d, H_S(n)\rangle\le 0\).

## Proof

Put \(\chi=i\circ f\circ\tau\).

1. **Dynamic subgroups.** `dynamicBaseRepresentability` (\(G\) is smooth,
   hence locally of finite presentation) gives closed subgroups
   \(P(\chi)\), \(U(\chi)\), \(Z(\chi)\) of \(G\) representing the parabolic,
   unipotent and centralizer functors of \(\chi\). They are affine, as closed
   subschemes of the affine \(G\). Take the Lie coordinates
   `Lie.finiteCoordinates` of \(U(\chi)\). The torus \(A_0\) is commutative,
   so it lies in \(Z(\chi)\) (`range_le_centralizer_groupHom_comp`); call
   \(s:A_0\to Z(\chi)\) the factorization.
2. **The determinant character.** Let \(\psi\) be the determinant of the
   adjoint action of \(Z(\chi)\) on \(\mathrm{Lie}\,U(\chi)\)
   (`Dynamic.centralizerAdjointAction`, `determinantCharacter`). Its
   restriction along \(s\) is the sum of the weights positive on
   \(\tau\), counted with multiplicity
   (`Dynamic.centralizerDeterminantCharacter_restrict`). It is fixed by every
   endomorphism of \(Z(\chi)\) lying over \(\delta\)
   (`Dynamic.centralizerDeterminantCharacter_invariant`), because \(\delta\)
   fixes \(\chi\) (`LeviTorus.fixed`).
3. **The fixed character of \(M\).**
   `TwistedHeightData.exists_fixedCharacter_pair_eq_inner` (module
   `CentralizerSideCharacter`) applied to \(\psi\) gives \(\varphi:M\to Z(\chi)\) with \(\varphi\circ i_Z=m\) and a
   \(\theta\)-fixed character \(\chi_M=\psi\circ\varphi\) of \(M\) with
   \(D.\mathrm{pair}(\chi_M,H)=\langle d,H\rangle\) for all \(H\) in the
   subtorus space, by the restriction formula of step 2.
4. **Unipotent groups of the chambers.** Choose a regular cocharacter
   \(\tau'\) with chamber \(S'\) (`RootRealization.exists_regular_cocharacter`)
   and put \(\chi'=i\circ f\circ\tau'\). By `RealizesUnipotent`,
   \(N(S)=U(\chi)(F)\) and \(N(S')=U(\chi')(F)\). The cocharacter \(\chi'\)
   lands in \(Z(\chi)\le P(\chi)\) (`Dynamic.centralizer_le_parabolic`), so
   it lifts to \(P(\chi)\).
5. **The Iwasawa factorization and the sign.** Write \(n=u\,m_x\,k\) along
   \(S\) (`TwistedHeightData.factor`), with \(u\in N(S)\), \(k\in U.K\) and
   \(m_x=\mathrm{embedM}(x)=i_Z(\varphi(x))\). The sign lemma
   `Dynamic.iwasawaDeterminantSign`, applied with \(K=U.K\) and the
   integral adjoint position for \(\tau'\), gives
   \(|\psi(\varphi(x))|_F\le 1\), that is \(|\chi_M(x)|_F\le 1\)
   (`rationalCharacterEval_characterRestrict`).
   `TwistedHeightData.pair_height_nonpos` (module `CentralizerDirection`) then
   gives \(D.\mathrm{pair}(\chi_M,H_S(n))\le 0\), which is
   \(\langle d,H_S(n)\rangle\le 0\) by step 3.
