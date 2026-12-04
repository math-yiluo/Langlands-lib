# The absolute torus character of a genuine principal series

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\), \(F\) a
nonarchimedean local field with \((n:F)\ne0\), and let \(P\) be a
`KPPrincipalSeriesCharacter`. It consists of a maximal commutative
subgroup \(\Omega\) of the covered diagonal torus \(\widetilde T\)
(`leviPreimage (BlockShape.singletons (m + 1)) σ`) and a genuine
character \(\omega\) of \(\Omega\). Its principal series is normalized
induction from \(\widetilde T\widetilde U\) of
\(\mathrm{Ind}_\Omega^{\widetilde T}\omega\) (module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl`). The scalar
value \(S_f(x)\) of a vector \(f\) is its torus function evaluated at
\(1\).

This module shows that \(|S_f|\) transforms under
\(\widetilde U\Omega\) by a positive character
\[
A_P=\delta^{1/2}\cdot|\omega(\,\cdot\,^n)|^{1/n}
\]
of \(\widetilde T\) that depends only on the projection to the torus
of \(\mathrm{GL}_{m+1}(F)\). On diagonal powers of an element \(\pi\) of
order one, \(A_P\) is the exponent character
\(\chi_P(\lambda)=A_P(\widetilde{\pi^\lambda})\), and the Weyl twist of
\(P\) by a lift of \(w\) has exponent character \(w\cdot\chi_P\) for the
action `weylAction` of the module
`Langlands.Group.GL.PositiveIntertwiningIntegral`. Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition I.2.3 and
its proof, pp. 62–64, PDF pp. 29–31) control the intertwining integrals
through functions of the torus component of the Iwasawa decomposition;
the positive character \(A_P\) plays that role here. Its construction
is internal to the Library: it uses only that \(n\)-th powers are
central in the covered torus and that \(\omega\) has absolute value one
over the kernel of the projection.

## Values of normalized induction

For a closed semidirect triple \(T=(U,M)\) of a locally compact group
\(G\), a subgroup \(\Omega\le M\) and a character \(\omega\) of
\(\Omega\), the generic lemmas concern the normalized induction from the
trivial character of \(U\) of
\(\tau=\mathrm{Ind}_\Omega^M\omega\):

- `inducedTorusValue_mul`: \(f(u\,m\,x)(l)=\delta^{1/2}(m)\,f(x)(lm)\)
  (from `normalizedInductionFunctor_covariant`);
- `inducedTorusValue_covariant`: torus functions satisfy
  \(\varphi(al)=\omega(a)\varphi(l)\) for \(a\in\Omega\);
- `inducedScalar_exists_openSubgroup`: the scalar values \(f(x)(1)\) are
  right invariant under an open subgroup;
- `nnnorm_halfModulus`: \(|\delta^{1/2}(l)|=\sqrt{\delta(l)}\);
- `nnnorm_inducedScalar_mul`:
  \(|f(u\,a\,y)(1)|=\sqrt{\delta(a)}\,|\omega(a)|\,|f(y)(1)|\) for
  \(u\in U\), \(a\in\Omega\);
- `inducedScalar_unipotent_mul`: \(f(uy)(1)=f(y)(1)\).

## Powers in the covered torus

`projection_commute_of_mem_leviPreimage`: elements of \(\widetilde T\)
have commuting projections. `pow_mem_center_leviPreimage`:
\(x^n\) is central in \(\widetilde T\), because
\((zxz^{-1})^n=x^n\) by the Library's
`pow_eq_of_map_eq_of_central_kernel`.
`mem_center_of_mem_ker`: elements over the identity are central.
`pow_mul_pow_inv_mul_pow_mem_ker`: \((x^ny^n)^{-1}(xy)^n\) lies over the
identity, since the projections commute.

## Root products

`GeneralLinear.upperRootProduct F w t` (module
`Langlands.Group.GL.UpperCorrectionHaar`) is the product of
\(|t_a|/|t_b|\) over \(a<b\) with \(w^{-1}a<w^{-1}b\).
`upperRootProduct_one_eq_mul` splits the full product
(\(w=1\)) into the product for \(w\) and the product over the roots of
\(U\cap wU^-w^{-1}\). `normalizedAbsUnits_zpow` gives
\(|\pi^e|=q^{-e}\), and `prod_inversionRoot_normalizedAbsUnits`
identifies the product over the roots at \(t=\pi^\lambda\) with
`inversionModulus F w λ` \(=\prod q^{\lambda_j-\lambda_i}\).

## The absolute character

- `kpTorusModulus σ D hn` is the modulus character of the lifted upper
  radical under conjugation by \(\widetilde T\), the modulus of the
  triple `kpParabolicTriple`. `kpTorusModulus_eq`: over the diagonal
  matrix of \(t\) it equals `upperRootProduct F 1 t`
  \(=\prod_{a<b}|t_a|/|t_b|\). This is the Library's
  `closedRestrictCharacter_eq_upperRootProduct` (module
  `Langlands.Covering.KazhdanPatterson.CoverBorelOrbit`) for the datum
  `kpBorelCoverDatum`. It is trivial over the identity
  (`kpTorusModulus_of_mem_ker`). `kpTorusHalfModulus` is its positive
  square root.
- `KPPrincipalSeriesCharacter.torusPow` is \(l\mapsto l^n\) into
  \(\Omega\): a maximal commutative subgroup contains the centre.
  `nnnorm_character_of_mem_ker`: \(|\omega|=1\) over the identity,
  because the kernel of the projection is killed by \(n\).
- `powerAbs hn` is \(l\mapsto|\omega(l^n)|^{1/n}\). It is a
  homomorphism because \((ll')^n=l^nl'^nc\) with \(c\) over the
  identity. On \(\Omega\) it equals \(|\omega|\) (`powerAbs_of_mem`).
- `absCharacter hn` is \(A_P=\delta^{1/2}\cdot\)`powerAbs`. On
  \(\Omega\) it is \(\sqrt{\delta}\,|\omega|\) (`absCharacter_of_mem`),
  it is trivial over the identity (`absCharacter_of_mem_ker`), and so it
  depends only on the projection
  (`absCharacter_eq_of_projection_eq`).

## Exponents and the Weyl action

`torusLift σ π λ` is a chosen lift of \(\pi^\lambda\) to \(\widetilde T\)
(`projection_torusLift`). `exponentCharacter hn π` is
\(\chi_P(\lambda)=A_P(\text{lift of }\pi^\lambda)\), an
`ExponentCharacter m`; `absCharacter_eq_exponentCharacter` evaluates
\(A_P\) at any lift of \(\pi^\lambda\).

`powerAbs_weylTwist`: the twist `P.weylTwist hg` by a lift \(g\) of
\(w\) has `powerAbs` equal to that of \(P\) at
\(g^{-1}lg\) (`torusPermutationConj`).
`exponentCharacter_weylTwist`: for \(\pi\) of order one,
\[
\chi_{P^{g}}=w\cdot\chi_P,\qquad
(w\cdot\chi)(\lambda)=\chi(\lambda\circ w)\prod_{(i,j)}q^{\lambda_j-\lambda_i}.
\]
Write \(R_1(t)\) for the full root product, \(R_w(t)\) for the product
for \(w\) and \(I(\lambda)\) for the inversion modulus at
\(t=\pi^\lambda\). The splitting gives \(R_1(t)=R_w(t)I(\lambda)\). The
Library's `upperRootProduct_one_mul_comp` gives
\(R_1(t)R_1(t\circ w)=R_w(t)^2\). Together they yield
\(R_1(t)=R_1(t\circ w)\,I(\lambda)^2\), so
\(\delta^{1/2}(\widetilde{\pi^\lambda})=
\delta^{1/2}(g^{-1}\widetilde{\pi^\lambda}g)\,I(\lambda)\), while
`powerAbs` is transported by conjugation.

## Scalar values

For \(f\) in the principal series of \(P\):

- `nnnorm_scalarValue_mul`: \(|S_f(u\,a\,y)|=A_P(a)\,|S_f(y)|\) for
  \(u\) in the lifted upper unipotent group `kpWhittakerSubgroup` and
  \(a\in\Omega\);
- `scalarValue_unipotent_mul`: \(S_f(uy)=S_f(y)\);
- `scalarValue_exists_openSubgroup`: \(S_f\) is right invariant under
  an open subgroup;
- `continuous_scalarValue`: hence \(S_f\) is locally constant and
  continuous.
