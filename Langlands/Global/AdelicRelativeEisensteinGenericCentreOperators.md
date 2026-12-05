# Generic centre operators separating two relative Eisenstein series

The module `Langlands.Global.AdelicRelativeEisensteinGenericCentreOperators` proves
`RelativeEisensteinGenericCentreOperatorsStatement`. This is the central separation
step in the proof of Lapid's Proposition 5, printed p. 323, applied to the Levi
\(M=M_Q\) as on printed p. 324.

## Statement

Let \(G\) be a connected reductive group over a number field \(F\), smooth of relative
dimension \(d\), with a maximal split torus and a generic cocharacter, and use the standard
parabolic family they determine. Let \(P_{I_1},P_{I_2}\subseteq Q=P_J\) be standard, with
nested Levi presentations \(t_k\) of \(P_{I_k}\) inside \(Q\), and \(I_1\subsetneq J\). Let
\(K\subseteq G(\mathbb A)\) be maximal compact and Iwasawa for \(P_{I_1}\), \(P_{I_2}\) and
\(Q\), and let \(\rho:G\to\mathrm{GL}_N\) be a matrix representation whose underlying morphism
of group schemes is a closed immersion (`IsClosedSubgroup rho`). Let \(\phi_k\) be
square-integrable inducing forms on \(P_{I_k}\) with respect to \(K\) and \(\rho\)
(`IsSquareIntegrableInducedForm`; \(\rho\) is the growth datum of the automorphy condition).
Let \(E_k(\lambda,g)\) be functions and \(D_k\) sets of complex parameters of \(P_{I_k}\) such
that, for every \(g\), \(\lambda\mapsto E_k(\lambda,g)\) is meromorphic in linear coordinates
on the whole parameter space with \(D_k\) an open dense set on which it is holomorphic
(`IsMeromorphicInCoordinatesOn`; \(D_k\) is the same for all \(g\)), and such that, separately,
\(E_k(\lambda)\) equals the relative Eisenstein series of \(\phi_k\) from \(P_{I_k}\) to \(Q\) at
every intrinsic \(R_k\)-regular parameter, for some threshold \(R_k\).
Fix real linear coordinates \(e_k\) on the real parameter spaces, and let \(Y\) be the locus
where the two parameters have equal ambient central components
(`equalAmbientParameterSubmodule`). Then there is a closed set \(S\) with
\(Y\subseteq\overline{Y\setminus S}\) with the following property. Take \(y\notin S\) with
imaginary parameters \(\lambda_k=i\,e_k(y_k)\in D_k\). Let \(x_k\) be the outer split part of
\(\rho_{P_k}+\lambda_k\) (`nestedSplitParameter`), and let \(E_2'\) be the height twist of
\(E_2(\lambda_2)\) by \(-\overline{x_1}-x_2\). There is \(z\) in the centre of the complexified
enveloping algebra of \(M(\mathbb A_\infty)\) such that, for every \(g\), the infinite Levi slice
\(b\mapsto E_1(\lambda_1)(b\,g)\) is smooth and \(z\) applied to it vanishes at \(1\), and the
infinite Levi slice of \(E_2'\) at \(g\) is smooth and the Hermitian adjoint of \(z\) applied to
it takes the value \(E_2'(g)\) at \(1\).

## Proof

Write \(\eta_2=-\overline{x_1}-x_2\) and \(\rho_Q\) for the half modulus of \(Q\).

1. *Finite expansions.* Positive matrix size follows from
   `positive_matrixRank_of_proper_nestedParabolic`. For \(k=1,2\) let \(P_k'\) be the
   intrinsic parabolic of \(M\) attached to \(t_k\). `relativeEisensteinReferenceSlices`
   gives a reference maximal compact subgroup, finitely many continued Eisenstein series
   \(S_{k,j}\) on \(M\) induced from square-integrable forms on \(P_k'\), each meromorphic
   in linear coordinates with holomorphy domain \(U_{k,j}\), and coefficients. Let
   \(U_k^0\) be the common pullback of the \(U_{k,j}\) along the restriction
   \(\lambda\mapsto\lambda|_{P_k'}\) of parameters; its imaginary trace (in the
   coordinates \(e_k\)) is open and dense. For \(\lambda_k\in D_k\cap U_k^0\), after one
   right translation, \(E_k(\lambda_k)\) at the reference compact is the outer
   half-modulus factor \(\delta_Q^{1/2}(m)\) times a finite combination of the
   \(S_{k,j}(\lambda_k|_{P_k'})(m)\). The membership in \(D_k\) is needed here as well as
   the membership in \(U_k^0\): the set \(D_k\) is only complex open dense and may contain
   few or no imaginary parameters.
2. *Two finite central relations.* The first family comes from a proper parabolic of
   \(M\). `finiteContinuedEisensteinCenterEquation` gives one monic central relation
   for all its members. Let \(\rho_{P_1'}\) be the half modulus of
   \(P_1'\subsetneq M\) and let \(\nu_1=\lambda_1|_{P_1'}\). The monic variable is
   \(\kappa_1\), the pairing of \(\rho_{P_1'}+\nu_1\) with a positive logarithmic direction
   \(C\) of \(P_1'\). For the second family, `finiteEisensteinCenterQuotients` gives a
   finite-dimensional algebra \(B\) and algebra maps \(q_\nu\) from the centre to \(B\),
   continuous in \(\nu\). At a parameter \(\nu_2\) in the common holomorphy domain of the
   second family, every central \(a\) with \(q_{\nu_2}(a)=1\) has a central \(w_1\) such
   that the product \(a\,w_1\) acts as the identity on the smooth infinite slices of every
   member.
3. *Monic operator and its adjoint.* The inverse character shift by \(\rho_Q\) (not the
   intrinsic \(\rho_{P_1'}\)) turns the monic relation into an operator \(p_1\) for the
   ambient left Levi action. Its adjoint is monic in \(\overline{\kappa_1}\)
   (`adelicCenterAdjoint_monic`).
4. *Determinant test.* `relativeEisensteinModulusDirection` and
   `relativeEisensteinModulusCentralRestriction` give a direction \(v_0\) of the first
   parameter. Moving along \(v_0\) keeps \((y_1,y_2)\) in \(Y\) and keeps \(x_1\) fixed,
   while \(\overline{\kappa_1}\) changes at a nonzero rate. The coefficient map is
   \(q_{\nu_2}\) after the character shift by \(\rho_Q+\eta_2\), with
   \(\nu_2=\lambda_2|_{P_2'}\). Its scalar observations are continuous
   (`continuous_movingCenterShift_observation`). The test with an auxiliary parameter,
   `exists_closed_exception_of_monic_center_operator_with_auxiliary`, then gives a closed
   set \(S_0\) whose complement is dense in \(Y\). Off \(S_0\), some central \(w_0\)
   makes \(a=\mathrm{shift}_{\rho_Q+\eta_2}(p_1^*w_0)\) satisfy \(q_{\nu_2}(a)=1\).
5. *The operator.* Let \(W_k\) be the imaginary trace of \(U_k^0\) in the coordinates
   \(e_k\) and \(O=W_1\times W_2\). The exceptional set is \(S=S_0\cup O^{c}\). It is
   closed, and its complement is dense in \(Y\) because \(O\) is open with dense trace on
   \(Y\) (`dense_restrict_equalAmbientParameterProduct`). Take \(y\notin S\) with
   \(\lambda_k\in D_k\). Then \(\lambda_k\in D_k\cap U_k^0\), so step 1 applies to both
   series. Step 2 applied to \(a\) gives \(w_1\) with \(a\,w_1\) acting as the identity
   on the second family. Put \(w=w_0\cdot\mathrm{shift}_{\rho_Q+\eta_2}^{-1}(w_1)\) and
   \(z=w^*p_1\). Then \(\mathrm{shift}_{\rho_Q}(z)\) kills every slice of the first family
   by the monic relation, and \(\mathrm{shift}_{\rho_Q+\eta_2}(z^*)=a\,w_1\) fixes every
   slice of the second family. `relativeLeviSliceCenterAction` transfers both identities
   from the finite slices to the actual relative series, the first with the zero twist
   and the second with the twist \(\eta_2\).

## Role and provenance

Lapid proves the vanishing part of his Proposition 5 (E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), §6, printed p. 323, applied on the Levi \(M_Q\) on printed p. 324) by noting that
the regularized integral is an invariant pairing between induced
representations that admit no nonzero invariant pairing for parameters in
general position (compare Jacquet–Lapid–Rogawski, *Periods of automorphic
forms*, §12, pp. 207–208). This module replaces that argument by an explicit
operator from the centre of the complexified enveloping algebra of
\(M(\mathbb A_\infty)\): it annihilates the first series and its adjoint fixes
the height-twisted second series. Together with adjointness of the Levi centre
for the regularized Levi integral, this forces the regularized integral to
vanish. The route is derived; the construction of the operator (finite central
relations, the determinant test along the intrinsic modulus direction) is
internal to the Library and is not taken from a published source.
