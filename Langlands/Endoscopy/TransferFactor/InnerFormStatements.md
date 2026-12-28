# Statements on the relative transfer factor of an inner form

For the Weil-domain versions, see [WeilInnerFormStatements](WeilInnerFormStatements.md).
The propositions here use the unsatisfiable fixed-data predicate of `RelativeStatements`;
see the scope discussion in [WeilRelativeStatements](WeilRelativeStatements.md).

`Langlands.Endoscopy.TransferFactor.InnerFormStatements` states results of
Langlands–Shelstad, *On the definition of transfer factors* (1987), for the
[relative factor of an inner form](InnerForm.md). Here $G'$ is an inner form of the
quasi-split group $G$, given by $\psi:G'(K)\simeq G(K)$, and a cochain
$u:\mathrm{Aut}(K/F)\to G_{sc}(K)$ realizes the inner twist (`IsInnerTwistCochain`). It
also states the compatibility of that factor with the
[quasi-split relative factor](Relative.md). Nothing here is proved.

## Hypotheses

The fixed data are as in the [quasi-split statements](RelativeStatements.md). Every
statement assumes `IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH`
and that the points of $G'(F)$ or $G(F)$ involved are strongly regular
(`IsStronglyRegularPoint`). For an inner form, the statements also assume
`IsBaseChangePointIso F K ψ`.

- `IsBaseChangePointIso F K ψ` says that $\psi$ is the map on $K$-points of an
  isomorphism $\varphi:G'_K\cong G_K$ of group schemes over $K$. Concretely, under the
  identification `affinePointsBaseChangeMulEquiv F K K` of $G(K)$ with the $K$-points
  of $G_K$ (and likewise for $G'$), $\psi$ is postcomposition with $\varphi$. LS take
  $\psi$ to be an isomorphism of algebraic groups over $\bar F$. An abstract
  isomorphism of the groups of $K$-points need not be of this kind.

## Statements

- `InnerFormRelativeFactorIndependenceStatement` (LS Theorem 3.7.A). Two values $r$,
  $r'$ of `IsInnerFormRelativeFactorValue` for the same pairs
  $(\gamma_H,\gamma_G)$, $(\bar\gamma_H,\bar\gamma_G)$ are equal. The values may come
  from different choices: admissible embeddings, $a$-data, χ-data, the torus $U$ with
  its maps `left` and `right`, and different cochains $u$, $u'$ for the same $\psi$.
  The mathematical reason the cochain may vary is as follows. Two cochains realizing $\psi$
  differ by a cochain $z$ with values in $Z_{sc}$, because conjugation by
  $u'(\sigma)u(\sigma)^{-1}$ is trivial on $G$. Replacing $u$ by $zu$ multiplies both
  $v(\sigma)$ and $\bar v(\sigma)$ by $z(\sigma)$, and
  $(z(\sigma)^{-1},z(\sigma))$ is trivial in $U=(T_{sc}\times\bar T_{sc})/Z_{sc}$.
- `InnerFormRelativeFactorTransitivityStatement` (LS Lemma 4.1.A). For three pairs
  with $\gamma_G^1,\gamma_G^2,\gamma_G^3\in G'(F)$ and one cochain $u$,
  $\Delta(1;2)\,\Delta(2;3)=\Delta(1;3)$.
- `InnerFormRelativeFactorConjugacyStatement` (LS Lemma 4.1.C, relative form). Suppose
  $\gamma_H^1$ is conjugate to $\gamma_H$ under $H(K)$ (stable conjugacy) and
  $\gamma_G^1=g\gamma_Gg^{-1}$ with $g\in G'(F)$. Then
  $\Delta(\gamma_H^1,\gamma_G^1;\bar\gamma_H,\bar\gamma_G)=\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$.
  LS state the lemma for the absolute factor
  $\Delta(\gamma_H,\gamma_G)=\Delta(\bar\gamma_H,\bar\gamma_G)\,\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$,
  so the two forms are equivalent.
- `InnerFormQuasiSplitCompatibilityStatement` (LS (3.7)). Take $G'=G$, the identity
  `MulEquiv.refl` for $\psi$ and the constant cochain $1$. Then a value of
  `IsInnerFormRelativeFactorValue` equals a value of the quasi-split
  `IsRelativeFactorValue` at the same strongly regular pairs. The mathematical
  reason, which is not formalized, is as follows. With $u=1$, the
  relative cocycle is the image of $(v^{-1},\bar v)$, where $v$, $\bar v$ are the
  cocycles of `IsInvariantCocycle` for the two pairs. Since $s_U$ restricts to $s_T$
  and $\bar s_T$, the pairing $\langle\mathrm{inv},s_U\rangle$ equals
  $\langle v,s_T\rangle^{-1}\langle\bar v,\bar s_T\rangle$. This is the quotient
  $\Delta_{III_1}(\gamma_H,\gamma_G)/\Delta_{III_1}(\bar\gamma_H,\bar\gamma_G)$ of the
  absolute terms, each $\langle\mathrm{inv},s_T\rangle^{-1}$. The other four terms
  are those of `deltaQuasiSplitPart`.

## Scope

- Only nonarchimedean $F$ is covered, and only the case where `D.group` is an
  L-group of $H$, as in the definitions.
- The transitivity and conjugacy statements use one cochain $u$ for all the values.
  By the independence statement the choice of $u$ does not matter.
