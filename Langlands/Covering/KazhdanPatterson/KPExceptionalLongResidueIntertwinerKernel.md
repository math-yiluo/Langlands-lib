# Local intertwining maps into \(\mathcal F_0(\omega)\) and the kernel of the long intertwiner

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.1,
p. 114, using Proposition II.1.2, p. 110) write the normalized long
intertwining operator \(\tilde I_{w_0}\) on the Eisenstein sections
\(\mathcal F_0(\omega)\) of an exceptional character \(\omega\), on a pure
tensor, as a scalar times the tensor product of the local long intertwining
operators; so at a finite place \(v\) it factors through the image of the
local long intertwining operator. The module
`KPExceptionalLongResidueIntertwinerKernel` proves the part of that
consequence concerning a single local intertwining map
\(T:V(P)\to\mathcal F_0(\omega)\): \(\tilde I\) kills \(T x\) whenever the
local long intertwiner kills \(x\). The argument is derived and does not use
the tensor product formula: the functional \(x\mapsto\tilde I(Tx)(y)\), for
\(y\) commuting with the image of the local cover, factors through the
Jacquet module, where the splitting of Proposition I.2.1 (p. 61) and
Lemma I.2.7 (p. 71) control the kernel of the local long intertwiner.

## Results

**Abstract form** (`apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners`).
Let \(\tilde G\) be a Kazhdan–Patterson cover of \(\mathrm{GL}_r(F)\) over a
nonarchimedean local field, \(R\) inducing data with central character
\(\omega_R\) and \(V(R)\) its genuine principal series, \(g_0\) a lift of the
permutation matrix of \(w_0\), and \(I:V(R)\to V({}^{w_0}R)\) a nonzero
intertwiner (`KPPrincipalSeriesIntertwiner`). Let \(j:\tilde G\to E\) be a
homomorphism to a group, \(S\) a space of functions on \(E\) and
\(\Phi\) a map on functions such that

1. \(\Phi\) is linear on \(S\);
2. \(\Phi(\rho(j(k))f)=\rho(j(k))\Phi(f)\) for \(f\in S\), with \(\rho\) right
   translation (`Whittaker.rightTranslation`);
3. every \(e\in E\) is \(y\,j(k)\) with \(y\) commuting with the image of
   \(j\);
4. \(\Phi f(j(u)e)=\Phi f(e)\) for \(f\in S\) and \(u\) in the unipotent
   radical `U` of `kpParabolicTriple σ D hn (BlockShape.singletons r)`;
5. for \(z\) in a set \(Z\) of central elements of the covered torus on which
   the Weyl twists \({}^{w}\omega_R\) (`kpWeylTwist`, any lifts) are pairwise
   distinct,
   \(\delta^{-1/2}(z)\,\Phi f(j(z)e)={}^{w_0}\omega_R(z)\,\Phi f(e)\), with
   \(\delta^{-1/2}\) the `inverseHalfModulus` of the triple.

Then for every linear \(T:V(R)\to E\to\mathbb C\) in
`rightTranslationIntertwiners` (values in \(S\), \(T(\pi(k)x)=\rho(j(k))Tx\)),
\(\Phi(Tx)=0\) whenever \(Ix=0\).

**Kazhdan–Patterson form**
(`kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero`). In the setting of
`KPExceptionalLongResidueLocalFactorizationStatement`: a covolume-one adele
Haar measure, an injective coefficient character \(\varepsilon\), an
Eisenstein character \(\omega\) (`IsKPEisensteinCharacter`) with real exponent
\(l\) that is exceptional (`IsKPAdelicExceptionalCharacter`), meromorphic
normalizing factors \(\Lambda_{ij}\), the continued long intertwining integral
`Iw` (equal, on the dominant chamber, to `borelIntertwiningIntegral` for the
reversal permutation divided by a height character, and meromorphic on a set
`V`) and its normalized limit
\(\tilde I\) at \(0\) (`IsKPExceptionalResidue`). Let \(v\) be a finite place,
\(j_v\) = `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, \(P\) local
inducing data whose central character agrees with \(\omega\) through \(j_v\)
on the power-centre preimage, \(g\) a lift of the permutation matrix of the
longest permutation and \(I:V(P)\to V({}^{w_0}P)\) a nonzero intertwiner. Then
\(\tilde I(Tx)=0\) for every \(T\) in
`rightTranslationIntertwiners (V(P)) j_v (kpEisensteinSections …)` and every
\(x\) with \(Ix=0\).

`exists_eq_mul_kpFinitePlaceAdelicEmbedding` states hypothesis 3 for \(j_v\):
every element of the adelic cover is \(y\,j_v(k)\) with \(y\) commuting with
the image of \(j_v\) (`RestrictedProductCocycleData.exists_eq_localCommutant_mul_localEmbedding`,
via `kpFinitePlaceAdelicEmbedding_apply`).

## Proof of the abstract form

By the intertwining property and hypothesis 2,
\(\Phi(T(\pi(k)x))(y)=\Phi(Tx)(y\,j(k))\). Fix \(y\) commuting with the image
of \(j\) and put \(\lambda(x)=\Phi(Tx)(y)\), a linear functional on \(V(R)\)
(hypothesis 1, since \(T x\in S\)). For \(u\) in the unipotent radical,
\(\lambda(\pi(u)x)=\Phi(Tx)(y\,j(u))=\Phi(Tx)(j(u)\,y)=\lambda(x)\) by
hypothesis 4; for \(z\in Z\), the same computation with hypothesis 5 gives
\(\delta^{-1/2}(z)\lambda(\pi(z)x)={}^{w_0}\omega_R(z)\lambda(x)\). The
Jacquet-module lemma `kpPrincipalSeries_functional_eq_zero_of_mem_ker`
(Kazhdan–Patterson, Proposition I.2.1 and Lemma I.2.7) then gives
\(\lambda(x')=0\) for every \(x'\in\ker I\).

For \(e\in E\) write \(e=y\,j(k)\) (hypothesis 3). Then
\(\Phi(Tx)(e)=\Phi(T(\pi(k)x))(y)=\lambda(\pi(k)x)\), and
\(I(\pi(k)x)=\pi'(k)(Ix)=0\) because \(I\) intertwines. Hence
\(\Phi(Tx)=0\).

## Proof of the Kazhdan–Patterson form

Apply the abstract form to the local cover at \(v\), \(E\) the adelic cover,
\(j=j_v\), \(S=\mathcal F_0(\omega)\) (`kpEisensteinSections`) and
\(\Phi=\tilde I\), with

\[
Z=\{z:\ j_v(z)\in M,\ \delta_v^{-1/2}(z)\,\delta_{B}^{1/2}(j_v(z))=1\},
\]

where \(M\) is the power-centre preimage (`kpPowerCenterPreimage`),
\(\delta_v^{-1/2}\) the local inverse half modulus and \(\delta_B^{1/2}\) the
adelic `borelHalfModulus`. The hypotheses are checked as follows.

1. Linearity: `kpLongResidue_add_smul`.
2. Equivariance: `kpLongResidue_rightTranslation_of_infinite_eq_one` applies
   to every element with trivial archimedean component, which \(j_v(k)\) has
   (`infinite_kpNumberFieldAdelicProjection_localEmbedding`). Its filter
   hypothesis is `neBot_nhdsWithin_kpExceptionalResidueDomain`.
3. `exists_eq_mul_kpFinitePlaceAdelicEmbedding`.
4. `isBorelInducedLaw_kpLongResidue` gives \(\tilde I f\) the left
   transformation law of the Borel-induced functions for the conjugate
   character \(\omega_1={}^{w_0}\omega\) (`kpEisensteinWeylCharacter` of the
   reversal permutation, `isConjugateCharacter_iff_kpEisensteinWeylCharacter`);
   its unipotent clause is left invariance under the lifted adelic unipotent
   radicals, which `apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent`
   transports to \(j_v\) of the local lifted unipotent group, containing the
   radical of the local triple by
   `kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent`.
5. For \(z\in Z\), the torus clause of the same law gives
   \(\tilde I f(j_v(z)e)=\omega_1(j_v(z))\,\delta_B^{1/2}(j_v(z))\,\tilde If(e)\);
   `kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding` identifies
   \(\omega_1(j_v(z))\) with \({}^{w_0}\omega_P(z)\), and the defining
   condition of \(Z\) cancels the moduli.

Separation on \(Z\): for \(w\ne w'\) (so \(r\ne0\)),
`exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter` gives a central
\(z\) over some \(\mathrm{diag}(t)\) with \(j_v(z)\in M\) at which the two
twists differ. At such \(z\) the local inverse half modulus is
\(\bigl(\prod_i|t_i|^{\rho_i}\bigr)^{-1}\)
(`kpParabolicTriple_inverseHalfModulus_of_diagonal`) and the global half
modulus is \(\prod_i|t_i|^{\rho_i}\)
(`borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal`), so \(z\in Z\).

The hypotheses are assembled in term mode: the completion at \(v\) carries two
ring structures through different instance paths, and goal-rewriting tactics
compare them slowly.
