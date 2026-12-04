# Test vectors for the composite of the two operators of a simple reflection

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\), where \(F\) is a
nonarchimedean local field and \((n:F)\neq0\). Let \(\widetilde T\) be the
covered diagonal torus, \(\widetilde N\) the lifted upper unipotent group and
\(V_M\) the lifted principal congruence subgroup of level \(M\)
(`kpLevelSubgroup`). A genuine principal series datum \(P\)
(`KPPrincipalSeriesCharacter`) consists of a maximal abelian subgroup
\(\Omega\subseteq\widetilde T\) and a genuine character \(\omega\) of
\(\Omega\). Write \(S_f\) for the scalar value function
(`KPPrincipalSeriesCharacter.scalarValue`) of a vector \(f\) of its principal
series, and \(\delta^{1/2}\) for `kpTorusHalfModulus`.

Let \(g\) lie over the permutation matrix of the transposition of positions
\(k\) and \(k'=k+1\). Write \(\tilde u(b)\) for `kpTransvectionLift`,
\(\bar{\tilde u}(b)=g^{-1}\tilde u(b)\,g\), \(d=1+ts\), and
\(\tilde t(t,s)\) for the middle factor `kpSimpleCompositeTorus` of
`Langlands.Covering.KazhdanPatterson.KPSimpleCompositeBruhat`, which lies in
the covered diagonal torus when \(d\neq0\).

The two regularized operators of the simple reflection are defined only
when \(\sigma\) restricts on the diagonal torus to `torusPairing H c` for a
bimultiplicative \(H\) (hypothesis `hσ`; a central cocycle need not satisfy
it) and every element of \(\mu_n(F)\) has \(n\)-th power \(1\) (hypothesis
`hA`). Their regularized integrals are taken for an additive Haar measure
\(\mu\) on \(F\), for a Borel measurable structure on \(F\). Under `hσ` and
`hA`, `Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar` shows
that the composite of the two operators is a scalar \(C\) when the Weyl twist
by \(g\) changes the central character of \(P\). Under the same hypotheses,
and for a uniformizing element \(\varpi\), this module writes \(C\) as an
explicit double regularized integral.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
pp. 68–71) compute the composite through the rank-one Bruhat decomposition.
They do so on vectors supported near the big cell, with the operators
defined by analytic continuation. Here the operators are the regularized
integrals of `Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral`. The
test vectors are cut off to the conjugates \(a\,(\widetilde N\Omega V_M)\,a^{-1}\)
for \(a\) running over representatives of \(\widetilde T/\Omega\). Summing
over \(a\) replaces the character \(\omega\) by its trace, which vanishes
away from the centre of \(\widetilde T\). This averaging is not taken from
the source.

## Finite sums of regularizable functions

\(L_\kappa\) denotes `kpRegularizedIntegral μ n κ`.

- `IsKPRegularizable.zero`, `IsKPRegularizable.sum`: the zero function and
  finite sums of regularizable functions are regularizable.
- `kpRegularizedIntegral_zero`, `kpRegularizedIntegral_sum`:
  \(L_\kappa(0)=0\), and \(L_\kappa\) of a finite sum of regularizable
  functions is the sum of their values (by induction from
  `kpRegularizedIntegral_add`).

## Conjugation in the covered torus

- `projection_commutator_leviPreimage`,
  `commutator_mem_center_leviPreimage`: a commutator \(aba^{-1}b^{-1}\) in
  \(\widetilde T\) lies over the identity, since the diagonal torus is
  commutative. So it lies in the image of \(\mu_n(F)\), which is central.
- `KPPrincipalSeriesCharacter.conj_mem_subgroup`, `subgroup_normal`:
  \(\Omega\) is normal in \(\widetilde T\). Indeed
  \(aba^{-1}=(aba^{-1}b^{-1})\,b\), and the centre of \(\widetilde T\) lies
  in the maximal abelian subgroup \(\Omega\).
- `conjCharacter x`, for \(x\in\Omega\): the homomorphism
  \(a\mapsto\omega(axa^{-1}x^{-1})\) on \(\widetilde T\). The commutators
  \(bxb^{-1}x^{-1}\) are central, which gives multiplicativity.
  - `conjCharacter_apply_of_mem`: it is trivial on \(\Omega\), since
    \(\Omega\) is commutative.
  - `conjCharacter_eq_one_iff`: it is trivial exactly when \(x\) is central
    in \(\widetilde T\). The commutator is the image of some
    \(\zeta\in\mu_n(F)\), \(\omega\) restricts to the faithful coefficient
    character there, so \(\omega(axa^{-1}x^{-1})=1\) forces \(\zeta=1\).
- `character_conj`: \(\omega(axa^{-1})=\omega(axa^{-1}x^{-1})\,\omega(x)\).
- `sum_character_conj`: if \(\widetilde T/\Omega\) is finite, then for
  \(x\in\Omega\), writing \(\bar a\) for the chosen representative
  (`Quotient.out`) of a coset,
  \[
    \sum_{j\in\widetilde T/\Omega}\omega(\bar j\,x\,\bar j^{-1})=
    \begin{cases}|\widetilde T/\Omega|\,\omega(x)&x\text{ central in }\widetilde T,\\
    0&\text{otherwise.}\end{cases}
  \]
  The character `conjCharacter x` factors through the finite group
  \(\widetilde T/\Omega\). Mathlib's `sum_hom_units` gives the sum of a
  homomorphism from a finite group to \(\mathbb C^\times\): it is the order
  of the group for the trivial homomorphism and \(0\) otherwise.

## Test vectors

`kpLevelSubgroup_antitone`: \(V_b\subseteq V_a\) for \(a\le b\).

The set \(\widetilde N\Omega V\) is `KPPrincipalSeriesCharacter.cellSet hn V`
of `Langlands.Covering.KazhdanPatterson.KPSimpleCongruence`.

- `mul_mem_cellSet`, `torus_mul_mem_cellSet`, `mul_mem_cellSet_right`,
  `one_mem_cellSet`: \(\widetilde N\Omega V\) is stable under left
  multiplication by \(\widetilde N\) and by \(\Omega\), and, for a subgroup
  \(V\), under right multiplication by \(V\). It contains \(1\). Stability
  under \(\Omega\) uses that \(\widetilde T\) normalizes \(\widetilde N\).
- `cellTestScalar hn V a f₀` is the function
  \(y\mapsto S_{f_0}(y)\) if \(a^{-1}ya\in\widetilde N\Omega V\), and \(0\)
  otherwise.
- `exists_scalarValue_eq_cellTestScalar`: let \(S_{f_0}\) be right invariant
  under an open subgroup \(K_0\). Let \(V\) be an open subgroup and
  \(a\in\widetilde T\) with \(aVa^{-1}\subseteq K_0\). Then some vector
  \(h\) has \(S_h=\) `cellTestScalar hn V a f₀`. The function is left
  invariant under \(\widetilde N\) and transforms on the left under
  \(\Omega\) as \(S_{f_0}\) does: \(a^{-1}\widetilde N a=\widetilde N\) and
  \(a^{-1}\Omega a=\Omega\). It is right invariant under the open subgroup
  \(aVa^{-1}\), the set of \(k\) with \(a^{-1}ka\in V\): the cut-off
  condition is unchanged since \(a^{-1}yka=(a^{-1}ya)(a^{-1}ka)\), and
  \(S_{f_0}\) is unchanged since \(aVa^{-1}\subseteq K_0\). So the characterization
  `KPPrincipalSeriesCharacter.exists_scalarValue_eq` applies.

## The kernels

- `cellKernel hn hk g V a f₀ t s` is
  \(S_{f_0}\bigl(a\,\bar{\tilde u}(t)\tilde u(s)\,a^{-1}\bigr)\) if
  \(\bar{\tilde u}(t)\tilde u(s)\in\widetilde N\Omega V\), and \(0\)
  otherwise.
- `simpleCompositeKernel hn hk hg ϖ M t s` is the function
  \(\Phi_M(t,s)\): it is \(0\) if \(d=0\). For \(d\neq0\) it is
  \(\delta^{1/2}(\tilde t(t,s))\,\omega(\tilde t(t,s))\) when
  \(\tilde t(t,s)\) is central in \(\widetilde T\) and
  \(v(t/d)\le v(\varpi)^M\), and \(0\) otherwise. On central elements
  \(\omega\) is evaluated through `centralCharacter`.

Assume that \(\sigma\) restricts on the diagonal torus to the parameter-\(c\)
torus pairing `torusPairing H c` of a bimultiplicative \(H\) (hypothesis
`hσ`), that \(\mu_n(F)\) is killed by \(n\) (hypothesis `hA`), and that \(\varpi\) is a uniformizing element. Let \(M\) be a good
level (`IsKPGoodLevel`) such that every \(x\) with
\(v(x-1)\le v(\varpi)^M\) is an \(n\)-th power.

- `cellKernel_eq_of_mem`: let \(S_{f_0}\) be right invariant under \(K_0\)
  and \(a\in\widetilde T\) with \(aV_Ma^{-1}\subseteq K_0\). Suppose
  \(d\neq0\), \(v(t/d)\le v(\varpi)^M\) and \(\tilde t(t,s)\in\Omega\).
  Then the cut-off kernel at \((t,s)\) for \(V_M\) and \(a\) equals
  \(\delta^{1/2}(\tilde t)\,\omega(a\tilde t a^{-1})\,S_{f_0}(1)\), where
  \(\tilde t=\tilde t(t,s)\). By `mem_cellSet_iff` the point lies in the
  cell. The Bruhat decomposition `kpSimpleComposite_bruhat` gives
  \[
    a\,\bar{\tilde u}(t)\tilde u(s)\,a^{-1}=
    \bigl(a\tilde u(s/d)a^{-1}\bigr)\,\bigl(a\tilde t a^{-1}\bigr)\,
    \bigl(a\bar{\tilde u}(t/d)a^{-1}\bigr).
  \]
  The first factor lies in \(\widetilde N\). The last lies in
  \(aV_Ma^{-1}\subseteq K_0\) by `kpCanonicalRootLift_mem_kpLevelSubgroup`. Finally
  \(\delta^{1/2}(a\tilde ta^{-1})=\delta^{1/2}(\tilde t)\), since
  \(\delta^{1/2}\) is a homomorphism to a commutative group.
- `sum_cellKernel`: if \(\widetilde T/\Omega\) is finite and
  \(\bar jV_M\bar j^{-1}\subseteq K_0\) for every coset \(j\), then
  \[
    \sum_{j\in\widetilde T/\Omega}\text{cellKernel}(V_M,\bar j,f_0)(t,s)=
    |\widetilde T/\Omega|\,S_{f_0}(1)\,\Phi_M(t,s).
  \]
  Off the cell both sides vanish by `mem_cellSet_iff`. On the cell the
  previous item and `sum_character_conj` apply.

## The change of variables

Let \(\mu\) be an additive Haar measure on \(F\). Let \(\kappa\) be the
multiplier `simpleMultiplier` of \(P\), and \(\kappa'\) that of
`P.weylTwist hg` with \(g^{-1}\).

- `isKPRegularizable_regularizedSimpleScalar`: the function
  \(s\mapsto\) `regularizedSimpleScalar` \((f,\,g\tilde u(s)x)\) is
  \(\kappa'\)-regularizable. By `exists_regularized_simple_intertwiner` it
  is the integrand `simpleIntegrand` of the Weyl twist at the image of \(f\)
  under the regularized operator.
- `cellKernel_regularized`: let \(a\in\widetilde T\) and let \(h\) have
  \(S_h=\) `cellTestScalar hn V a f₀`. Then
  \(t\mapsto\text{cellKernel}(V,a,f_0)(t,s)\) is \(\kappa\)-regularizable
  for every \(s\). Its value \(s\mapsto L_\kappa(\cdots)\) is
  \(\kappa'\)-regularizable, and
  \[
    L_{\kappa'}\Bigl(s\mapsto L_\kappa\bigl(t\mapsto
      \text{cellKernel}(V,a,f_0)(t,s)\bigr)\Bigr)=
    \text{compositeSimpleScalar}(h,1).
  \]
  Let \(a^{-1}\) lie over \(\mathrm{diag}(\tau)\), and put
  \(\beta=\tau_k/\tau_{k'}\), \(\beta'=\tau_{k'}/\tau_k\). Then
  \(a\bar{\tilde u}(t)a^{-1}=\bar{\tilde u}(\beta t)\) and
  \(a\tilde u(s)a^{-1}=\tilde u(\beta's)\) (`inv_mul_lowerLift_mul`,
  `inv_mul_kpTransvectionLift_mul`). So the cut-off kernel at \((t,s)\) is
  \(S_h\bigl(\bar{\tilde u}(\beta t)\tilde u(\beta's)\bigr)\). The dilation
  rule `kpRegularizedIntegral_comp_mul` turns the two dilations into the
  factors \(|\beta|^{-1}\) and \(|\beta'|^{-1}\), whose product is \(1\).

## The constant of the composite

- `exists_compositeSimpleScalar_eq_kernel`: suppose the Weyl twist by \(g\)
  changes the central character of \(P\). Then there is \(C\in\mathbb C\)
  with \(\text{compositeSimpleScalar}(f,x)=C\,S_f(x)\) for all \(f\) and
  \(x\), and a level \(M>0\) with the following properties. Every \(x\) with
  \(v(x-1)\le v(\varpi)^M\) is an \(n\)-th power of a unit. The function
  \(t\mapsto\Phi_M(t,s)\) is \(\kappa\)-regularizable for every \(s\). The
  function \(s\mapsto L_\kappa(t\mapsto\Phi_M(t,s))\) is
  \(\kappa'\)-regularizable. Finally
  \[
    C=L_{\kappa'}\Bigl(s\mapsto L_\kappa\bigl(t\mapsto\Phi_M(t,s)\bigr)\Bigr).
  \]

  The constant \(C\) comes from `exists_compositeSimpleScalar_eq`. Choose
  \(f_0\) with \(S_{f_0}(1)\neq0\): a translate of a vector with a nonzero
  scalar value (`exists_scalarValue_ne_zero`, `scalarValue_action`). Let
  \(K_0\) be an open subgroup under which \(S_{f_0}\) is right invariant.
  The quotient \(\widetilde T/\Omega\) is finite (`finite_quotient`). The
  intersection of the sets \(\{v:\bar jv\bar j^{-1}\in K_0\}\) is a
  neighbourhood of \(1\), so it contains \(V_{a_0}\) for a good level
  \(a_0\) (`exists_isKPGoodLevel_subset`). Take \(M\) to be the maximum of
  \(a_0\) and the Hensel level of `exists_pow_eq_of_valuation_sub_one_le`.
  For each coset \(j\) let \(h_j\) be the test vector cut off to
  \(\bar j(\widetilde N\Omega V_M)\bar j^{-1}\). Since \(1\) lies in the
  cell, \(\text{compositeSimpleScalar}(h_j,1)=C\,S_{h_j}(1)=C\,S_{f_0}(1)\).
  By `cellKernel_regularized`, this is the double regularized integral of
  the \(j\)-th cut-off kernel. Summing over \(j\) with
  `kpRegularizedIntegral_sum` and `sum_cellKernel` gives
  \(N\,C\,S_{f_0}(1)=N\,S_{f_0}(1)\,L_{\kappa'}L_\kappa(\Phi_M)\) with
  \(N=|\widetilde T/\Omega|\). Cancelling \(N\,S_{f_0}(1)\neq0\) gives the
  claim.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
In the proof of Theorem I.2.6, printed pp. 68–71, the composite of the two
intertwining operators of a simple reflection is a multiple of the identity
(by Proposition I.2.2), and the multiple is computed from the rank-one Bruhat
decomposition. The test vectors, the averaging over \(\widetilde T/\Omega\)
and the regularized integrals are not taken from the source.
