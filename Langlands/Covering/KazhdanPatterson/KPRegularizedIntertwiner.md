# The regularized intertwining operator of a simple reflection

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\). Here \(F\) is a
nonarchimedean local field with \((n:F)\neq0\). Let \(P\) be a
`KPPrincipalSeriesCharacter`, with inducing subgroup \(\Omega\) of the covered
diagonal torus, genuine character \(\omega\) and scalar value functions
\(S_f\). Let \(g\) lie over the permutation matrix of the transposition of
\(k\) and \(k'=k+1\). Assume that \(\sigma\) restricts on the diagonal torus to
`torusPairing H c` for a bimultiplicative \(H\) with values in \(\mu_n(F)\)
and an integer \(c\) (hypothesis `hσ`), and that every element of
\(\mu_n(F)\) has \(n\)-th power \(1\) (hypothesis `hA`); a central cocycle
need not satisfy `hσ`. Under these hypotheses, the module
`Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwiner` constructs an
intertwiner from the principal series of \(P\) to that of the Weyl pullback
`P.weylTwist hg`, for every genuine character \(\omega\). Its scalar values
are
\[
  S_{If}(x)=L\bigl(s\mapsto S_f(g^{-1}\tilde u(s)\,x)\bigr),
\]
where \(\tilde u(s)\) is the canonical lift `kpTransvectionLift` of
\(1+sE_{kk'}\). Here \(L\) is the regularized integral `kpRegularizedIntegral`
of the module `Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral` with
a multiplier \(\kappa\) defined below from `hσ` and `hA`. When the integrand is integrable and
\(\kappa(y)\neq|y|^{-n}\) for some \(y\in F^\times\), \(L\) is the integral
over \(F\) (`kpRegularizedIntegral_eq_integral`). Then \(I\) is the standard
intertwining integral of the simple reflection.

Notation: \(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F` and
\(\mu\) is an additive Haar measure on \(F\), for a Borel measurable
structure on \(F\).

## Balls

- `residueAbs_le_of_valuation_le`: \(|x|\le|y|\) whenever
  \(v(x)\le v(y)\) for the valuation \(v\) of `ValuativeRel`.
- `exists_residueAbs_le_subset`: every neighbourhood of \(0\) in \(F\)
  contains a closed ball \(\{|x|\le\delta\}\) with \(\delta>0\).
- `exists_ball_conj_kpTransvectionLift_mem`: for \(x\in\widetilde G\) and an
  open subgroup \(K\) there is \(\delta>0\) with
  \(x^{-1}\tilde u(e)\,x\in K\) whenever \(|e|\le\delta\). The map
  \(e\mapsto x^{-1}\tilde u(e)x\) is continuous
  (`continuous_kpTransvectionLift`) and sends \(0\) to \(1\).

## The integrand

`simpleIntegrand hn hk P g f x` is the function
\(\varphi_{f,x}(s)=S_f(g^{-1}\tilde u(s)\,x)\) on \(F\).

- `simpleIntegrand_uniform`: there is \(\delta>0\) with
  \(\varphi_{f,x}(s+e)=\varphi_{f,x}(s)\) for all \(s\) and all
  \(|e|\le\delta\). The function \(S_f\) is right invariant under an open
  subgroup \(K\) (`scalarValue_exists_openSubgroup`), and
  \(g^{-1}\tilde u(s+e)x=(g^{-1}\tilde u(s)x)(x^{-1}\tilde u(e)x)\).
- `exists_simpleIntegrand_eq_bruhatTorus`: there is \(R>0\) with
  \(\varphi_{f,x}(s)=S_f(T(s)\,x)\) for \(|s|>R\). Here \(T(s)\) is the middle
  factor `kpSimpleBruhatTorus` of the module
  `Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus`; it lies in the
  covered diagonal torus because \(s\neq0\) here. By
  `kpSimpleBruhat_eq`,
  \[
    g^{-1}\tilde u(s)\,x=\tilde u(s^{-1})\,\bigl(T(s)\,x\bigr)\,
      \bigl((gx)^{-1}\tilde u(s^{-1})\,(gx)\bigr).
  \]
  The left factor is removed by left invariance under the lifted upper
  unipotent group (`scalarValue_unipotent_mul`). The right factor lies in
  \(K\) once \(|s^{-1}|\le\delta\).

From here on the hypotheses `hσ` and `hA` are in force.

- `simpleCenterElement hg H c hA hσ y` is the central element
  \(z_y\) of `kpSimpleCenter`, regarded in \(\Omega\). A maximal abelian
  subgroup contains the centre of the covered torus.
- `simpleMultiplier hn P hg H c hA hσ y` is
  \(\kappa(y)=\delta^{1/2}(z_y)\,\omega(z_y)\), with \(\delta^{1/2}\) the
  half modulus `kpTorusHalfModulus`.
- `isKPRegularizable_simpleIntegrand`: \(\varphi_{f,x}\) satisfies
  `IsKPRegularizable n κ`. Uniform local constancy is
  `simpleIntegrand_uniform`. For \(|s|>R\) and \(|y^ns|>R\), the previous
  lemma and `kpSimpleBruhatTorus_pow_mul` give
  \(\varphi_{f,x}(y^ns)=S_f(z_yT(s)x)=\kappa(y)\,S_f(T(s)x)=\kappa(y)\,\varphi_{f,x}(s)\),
  by `scalarValue_mul`.
- `simpleIntegrand_unipotent_mul`: for \(u\) in the lifted upper unipotent
  group, \(\varphi_{f,uy}(s)=\varphi_{f,y}(s+u_{kk'})\), where \(u_{kk'}\) is
  the \((k,k')\) entry of the image of \(u\). Write
  \(\tilde u(s)\,u=\tilde N\,\tilde u(u_{kk'}+s)\) with \(N\) upper
  unipotent and \(N_{kk'}=0\). Then \(g^{-1}\tilde Ng\) is again a lift of an
  upper unipotent matrix (`permutation_inv_conj_mem_upperUnipotent_of_entry`,
  `conj_kpUpperUnipotentLift`), and \(S_f\) is invariant under it.
- `simpleIntegrand_torus_mul`: for \(b\) in the inducing subgroup of the Weyl
  pullback, lying over \(\operatorname{diag}(t)\),
  \[
    \varphi_{f,by}(s)=\delta^{1/2}(g^{-1}bg)\,\omega^{g}(b)\,
      \varphi_{f,y}\bigl(t_k^{-1}t_{k'}\,s\bigr),
  \]
  where \(\omega^g(b)=\omega(g^{-1}bg)\) is the character of `P.weylTwist hg`.
  This follows from
  \(g^{-1}\tilde u(s)\,b=(g^{-1}bg)\,g^{-1}\tilde u(t_k^{-1}t_{k'}s)\)
  (`inv_mul_kpTransvectionLift_mul`) and `scalarValue_mul`.

## The regularized operator

`regularizedSimpleScalar hn hk P hg H c hA hσ μ f x` is
\(L_\kappa(\varphi_{f,x})\), the value of `kpRegularizedIntegral μ n κ`.

- `regularizedSimpleScalar_unipotent_mul`: it is left invariant under the
  lifted upper unipotent group, because \(L_\kappa\) is translation invariant
  on the class (`kpRegularizedIntegral_comp_add`).
- `regularizedSimpleScalar_torus_mul`: for \(b\) in the inducing subgroup of
  the Weyl pullback,
  \(L_\kappa(\varphi_{f,by})=\delta^{1/2}(b)\,\omega^g(b)\,L_\kappa(\varphi_{f,y})\).
  By `kpRegularizedIntegral_comp_mul` the dilation by
  \(d=t_k^{-1}t_{k'}\) contributes \(|d|^{-1}\). The identity
  `kpTorusHalfModulus_eq_mul` for the single inversion root \((k,k')\) gives
  \(\delta^{1/2}(b)=\delta^{1/2}(g^{-1}bg)\,|d|^{-1}\).
- `exists_regularized_simple_intertwiner`: there is an intertwiner \(I\) from
  the principal series of \(P\) to that of `P.weylTwist hg` with
  \(S_{If}(x)=L_\kappa(\varphi_{f,x})\) for all \(f\) and \(x\). The function
  \(x\mapsto L_\kappa(\varphi_{f,x})\) is a scalar value function for the Weyl
  pullback (`exists_scalarValue_eq`), by the two covariance properties and
  right invariance under the open subgroup of \(f\). The assignment is
  additive and homogeneous by linearity of \(L_\kappa\) on the class, and it
  commutes with right translation. So `exists_intertwiner_of_scalar` applies.
  No condition on \(\omega\) is needed.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770),
§ I.2, define the intertwining operator of a simple reflection by the
convergent integral on an open region of exponents (Proposition I.2.3,
pp. 63–65, PDF pp. 30–32). They extend it by its rationality in the
unramified parameters. The operator here is defined at a fixed character by
the regularized integral instead; this construction is not taken from the
source. Where the integrals converge absolutely and some \(y\) has
\(\kappa(y)\neq|y|^{-n}\), the two agree, by
`kpRegularizedIntegral_eq_integral`.
