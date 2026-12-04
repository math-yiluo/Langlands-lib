# The composite of the two regularized operators of a simple reflection

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\). Here \(F\) is a
nonarchimedean local field and \((n:F)\neq0\). Assume throughout the
following two hypotheses.

- `hσ`: on pairs of diagonal matrices, \(\sigma\) is the torus pairing
  `torusPairing H c` of a bimultiplicative
  \(H:F^\times\times F^\times\to\mu_n(F)\) and an integer \(c\):
  \(\sigma(\operatorname{diag}(t),\operatorname{diag}(v))=
  \prod_{i<j}H(t_i,v_j)\cdot H(\det t,\det v)^c\).
- `hA`: every element \(a\) of the coefficient group \(\mu_n(F)\) has
  \(a^n=1\).

`hσ` is an assumption: a central cocycle with values in \(\mu_n(F)\) need not
satisfy it. The construction of both operators below uses it. Let \(\mu\) be
an additive Haar measure on \(F\), for a Borel measurable structure on \(F\).
It is the measure of every regularized integral \(L_\kappa\)
(`kpRegularizedIntegral μ n κ`) below.

Let \(P\) be a `KPPrincipalSeriesCharacter` with scalar value functions
\(S_f\). Let \(g\) lie over the permutation matrix of the transposition of
\(k\) and \(k'=k+1\). Under `hσ` and `hA`, the module
`Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwiner` constructs a
regularized intertwiner \(A\) from the principal series of \(P\) to that of
`P.weylTwist hg`. Its scalar values are
\(S_{Af}(x)=L_\kappa\bigl(s\mapsto S_f(g^{-1}\tilde u(s)\,x)\bigr)\), where
the multiplier \(\kappa\) is defined using `hσ` and `hA`. The same
construction for `P.weylTwist hg` and \(g^{-1}\) gives an operator \(B\)
back. The module `Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar`
proves this, under `hσ` and `hA` and for the measure \(\mu\): if the Weyl
twist by \(g\) changes the central character of \(P\), then \(B\circ A\)
multiplies every scalar value function by a single constant.

Notation: \(\tilde u(s)\) is `kpTransvectionLift` of \(1+sE_{kk'}\),
\(\varpi\) is a uniformizer, and \(z\in(\mathbb C^\times)^{m+1}\) is a
parameter of an unramified twist. `kpUnramifiedIwasawaMultiplier hϖ z x` is
\(\prod_i z_i^{e_i(x)}\), where \(x=u\,\operatorname{diag}(\varpi^{e})\,K\) is
an Iwasawa decomposition with \(K=\mathrm{GL}_{m+1}(\mathcal O)\).

## Linear

- `transvectionUnit_mem_integralSubgroup`: a transvection with integral
  entry lies in \(\mathrm{GL}_{m+1}(\mathcal O)\).
- `kpUnramifiedIwasawaMultiplier_one`,
  `kpUnramifiedIwasawaMultiplier_diagonalUnits`,
  `kpUnramifiedIwasawaMultiplier_of_mem`: the multiplier is \(1\) at the
  identity and on \(\mathrm{GL}_{m+1}(\mathcal O)\). On
  \(\operatorname{diag}(t)\) it is the diagonal unramified character
  \(\prod_i z_i^{\operatorname{ord}t_i}\).
- `kpUnramifiedDiagonalCharacter_comp_swap`: if \(z_k=z_{k'}\), the
  diagonal character is invariant under exchanging the entries \(k\) and
  \(k'\).
- `kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit`: if
  \(z_k=z_{k'}\), the multiplier is \(1\) at \(w\,u(e)\), where \(w\) is the
  permutation matrix of the transposition and
  \(u(e)=1+eE_{kk'}\). For integral \(e\) the element lies in
  \(\mathrm{GL}_{m+1}(\mathcal O)\). Otherwise the rank-one Bruhat identity
  `transvectionUnit_bruhat_diagonalUnits` writes \(w\,u(e)\) as
  \(u(e^{-1})\operatorname{diag}(d)\,k_0\) with \(k_0\) integral and
  \(d_k=-e^{-1}\), \(d_{k'}=e\). Then
  \(z_k^{-\operatorname{ord}e}z_{k'}^{\operatorname{ord}e}=1\).
- `kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit_mul`: if
  \(z_k=z_{k'}\), the multiplier is invariant under left multiplication by
  \(w\,u(e)\). Write \(X=U\operatorname{diag}(t)K\), put \(e'=U_{kk'}+e\),
  and factor \(u(e)\,U=N\,u(e')\) with \(N=u(e)\,U\,u(e')^{-1}\). Then \(N\)
  is upper unipotent with \(N_{kk'}=0\) (`transvection_conj_entry`), so
  \(w^{-1}Nw\) is again upper unipotent. Moving \(u(e')\) past the diagonal
  factor rescales its parameter:
  \(u(e')\operatorname{diag}(t)=\operatorname{diag}(t)\,u(t_k^{-1}t_{k'}e')\).
  Hence
  \(w\,u(e)X=(w^{-1}Nw)\,\operatorname{diag}(t\circ w)\,w\,u(t_k^{-1}t_{k'}e')\,K\),
  and the previous two items apply.

## Cover

Here \(z\) satisfies \(z_k=z_{k'}\). `kpUnramifiedTorusCharacter hϖ σ z` is
the unramified character of the torus preimage, and
`KPPrincipalSeriesCharacter.unramifiedTwist hϖ P z` is the twist of \(P\) by
it.

- `kpUnramifiedTorusCharacter_eq`: the torus character at an element over
  \(\operatorname{diag}(t)\) is the diagonal character at \(t\).
- `kpUnramifiedTorusCharacter_simpleReflection_of_eq`: the torus character is
  invariant under conjugation by \(g\).
- `kpUnramifiedTorusCharacter_kpSimpleCenter`: so it is \(1\) at the
  central elements \(z_y=g^{-1}t_yg\,t_y^{-1}\) of `kpSimpleCenter`.
- `kpUnramifiedMultiplier_simple`: the multiplier
  `kpUnramifiedMultiplier hϖ z` of the cover, which is the linear multiplier
  of the projection, satisfies
  \(\Phi(g^{-1}\tilde u(s)\,x)=\Phi(x)\). This is the linear statement above,
  because \(g^{-1}\) also lies over \(w\).
- `unramifiedTwist_character_apply`: the character of the twist is
  \(\omega\cdot\chi_z\) on the inducing subgroup.
- `weylTwist_unramifiedTwist`: twisting and the Weyl pullback by \(g\)
  commute.
- `simpleMultiplier_unramifiedTwist`: twisting does not change the
  multiplier \(\kappa\) of the regularization, because \(\kappa\) is
  evaluated at the elements \(z_y\).
- `regularizedSimpleScalar_of_unramified`: let \(f\) be a vector for the
  twist and \(f_0\) a vector for \(P\) with
  \(S_f(x)=\Phi(x)\,S_{f_0}(x)\) for all \(x\). Then the regularized scalar
  functions satisfy the same relation. The integrands differ by the constant
  \(\Phi(x)\), by `kpUnramifiedMultiplier_simple`, and the regularized
  integral is linear (`kpRegularizedIntegral_const_mul`).

## Regular

- `kpUnramifiedTorusCharacter_kpTorusPowerSection`,
  `kpUnramifiedTorusCharacter_torusPermutationConj_kpTorusPowerSection`:
  at the central element of `kpTorusPowerSection` over
  \(\operatorname{diag}(\varpi^n)\) in position \(j\), the torus character
  is \(z_j^n\). At its conjugate by a lift of the permutation \(w\) it is
  \(z_{w^{-1}j}^n\).
- `exists_ne_of_ne_swap`: a permutation other than the identity and the
  transposition of \(k\) and \(k'\) moves some position
  \(j\notin\{k,k'\}\).
- `centralCharacter_unramifiedTwist_apply`: the central character of the
  twist is the product of the central character of \(P\) and the torus
  character.
- `exists_isKPRegular_unramifiedTwist`: if the Weyl twist by \(g\) changes
  the central character of \(P\), then some unramified twist with
  \(z_k=z_{k'}\) has a regular central character (`IsKPRegular`). The
  parameters are \(z_i=2^{Ne_i}\), with \(e_i=i\) except \(e_{k'}=k\). For
  the transposition itself no \(N\) fails, since the torus character is
  invariant under it. For any other permutation \(w\neq1\), take a position
  \(j\notin\{k,k'\}\) moved by \(w\). Evaluating at the central element over
  \(\operatorname{diag}(\varpi^n)\) in position \(w j\) shows that at most
  one \(N\) fails, because \(e_j\neq e_{wj}\). Only finitely many \(N\) fail
  in total.

## Composite

- `exists_intertwiner_of_eq`: equal inducing data have an intertwiner that
  preserves scalar values.
- `exists_eq_smul_of_isKPRegular`: an endomorphism of the principal series
  of \(P\) is a scalar when the central character is regular. This follows
  from the bound on the dimension in `kpPrincipalSeriesHom`.
- `projection_inv_of_simpleReflection`, `weylTwist_weylTwist_inv`:
  \(g^{-1}\) lies over the same permutation matrix, and pulling back by \(g\)
  and then by \(g^{-1}\) returns \(P\) (`weylTwist_mul`, `weylTwist_one`).
- `compositeSimpleScalar hn hk P hg H c hA hσ μ f x` is the regularized
  double integral
  \[
    L_{\kappa'}\Bigl(s\mapsto L_\kappa\bigl(t\mapsto
      S_f(g^{-1}\tilde u(t)\,g\,\tilde u(s)\,x)\bigr)\Bigr).
  \]
  Here \(\kappa\) is the multiplier of \(P\) and \(\kappa'\) that of
  `P.weylTwist hg` with \(g^{-1}\).
- `regularizedSimpleScalar_of_scalarValue_eq`: if \(A\) has the scalar
  values of the regularized operator of \(P\), then the regularized scalar
  function of `P.weylTwist hg` at \(Af\) is `compositeSimpleScalar`.
- `exists_compositeSimpleScalar_eq`: assume `hσ` and `hA`, and let \(\mu\) be
  the additive Haar measure above. If the Weyl twist by \(g\) changes the
  central character of \(P\), there is \(C\in\mathbb C\) with
  \(\text{compositeSimpleScalar}(f,x)=C\,S_f(x)\) for all \(f\) and \(x\).
  Choose \(z\) by `exists_isKPRegular_unramifiedTwist` and let \(P_z\) be the
  twist. The composite of the two regularized operators for \(P_z\), followed
  by the identification of the double pullback with \(P_z\), is an
  endomorphism of the principal series of \(P_z\). So it is a scalar \(C\).
  The section equivalence `unramifiedSectionEquiv` multiplies scalar values
  by \(\Phi\). By `regularizedSimpleScalar_of_unramified`, applied at both
  levels, the composite for \(P_z\) at the image of \(f\) is \(\Phi(x)\) times
  the composite for \(P\) at \(f\). Cancelling \(\Phi(x)\neq0\) gives the
  claim for \(P\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
In the proof of Theorem I.2.6, printed p. 68 (PDF p. 35), they note that the
composite of the two operators of a simple reflection is a multiple of the
identity by Proposition I.2.2, for regular characters. They then determine
the multiple. Here the operators are the regularized ones at a fixed
character. Only the Weyl twist by the given transposition is assumed to
change the central character. The reduction to a regular character by an
unramified twist with equal parameters at the two positions is not taken
from the source.
