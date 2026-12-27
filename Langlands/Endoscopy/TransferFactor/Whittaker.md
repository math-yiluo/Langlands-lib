# Whittaker normalization and the variants Δ_D, Δ′

`Langlands.Endoscopy.TransferFactor.Whittaker` defines, for quasi-split $G$ over a
nonarchimedean local field $F$ and standard endoscopy, the Whittaker normalized
transfer factor and the two variants of Kottwitz–Shelstad.

The absolute factor $\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$
of Langlands–Shelstad (3.7) is `deltaZero` of the
[relative transfer factor](Relative.md). LS Theorem 3.7.A says that it does not depend
on the admissible embedding, the $a$-data or the χ-data. It does depend on the
$F$-splitting, which enters through $\Delta_I$.

## Sources

- R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*, Astérisque 255
  (1999), §5.3, printed pp. 61–67. On p. 63, $\Delta_0$ is the product of the four
  factors for an $(F,\theta)$-splitting. By p. 62 this generalizes the factor
  $\Delta_0$ of LS (3.7). On p. 65, $V=V_G-V_H$, where $V_G$ and $V_H$ are the Galois
  representations on $X^*(T_0)\otimes\mathbb C$ and $X^*(T_{H,0})\otimes\mathbb C$ for
  the tori of the splittings, and
  $\Delta_\lambda=\varepsilon_L(V,\psi)\,\Delta_0$. The splitting and the non-trivial
  additive character $\psi$ of $F$ are chosen so that they give the Whittaker datum
  $(B_0,\lambda)$, and $\Delta_\lambda$ depends only on $(B_0,\lambda)$.
- R. Kottwitz and D. Shelstad, *On splitting invariants and sign conventions in
  endoscopic transfer*, arXiv:1201.5658, §5.1 and §5.5.
  - (5.1.2): $\Delta_{III_2,D}=\langle\gamma,a(\chi^{-1})\rangle^{-1}$, and
    $\Delta_D=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2,D}\Delta_{IV}$. Only
    $\Delta_{III_2}$ changes.
  - $\Delta'$ is the factor $\Delta$ for the endoscopic datum $(H,s^{-1},\xi)$.
  - (5.5.1)–(5.5.2) and the end of §5.5 define
    $\Delta^\lambda_D=\varepsilon_L(V,\psi)\Delta_{D,0}$ and
    $\Delta'_\lambda=\varepsilon_L(V,\psi)\Delta'_0$, with the same
    $\varepsilon_L(V,\psi)$, not its inverse. In standard endoscopy $\Delta'_0$ is
    the LS factor $\Delta_0$ for $(H,s^{-1},\xi)$.

## Definitions

- `IsInverseDatum D D'` says that `D'` is $(H,s^{-1},\xi)$ for $D=(H,s,\xi)$: the two
  data have the same group `group` $=\mathcal H$, and `D'.s = D.s⁻¹`. The `conj`
  condition of an endoscopic datum determines its `cocycle` from `group` and `s`, so
  `D'` is determined up to the proof fields.
- `QuasiSplitChoice.invChi c` replaces the χ-data of `c` by $\{\chi_\alpha^{-1}\}$ in
  both forms (`chi` and `weilChi`). The theorem `QuasiSplitChoice.invChi_invChi`
  says that applying it twice gives `c` back.
- `deltaIIITwoD D q pair s₀ sH c` is the inverse of `deltaIIITwo` computed with the
  Weil group χ-data of `c.invChi`, that is $\langle\gamma,a(\chi^{-1})\rangle^{-1}$.
- `deltaZeroD D q a₀ dsc pair s₀ sH v γG c` is
  $\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2,D}\Delta_{IV}$. Its terms
  $\Delta_I,\Delta_{II},\Delta_{III_1},\Delta_{IV}$ are those of `deltaZero`, and
  $\Delta_{II}$ uses the χ-data $\chi$ of `c`.
- `IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ` says
  $\Delta(\gamma_H,\gamma_G)=\varepsilon\,\Delta_0(\gamma_H,\gamma_G)$ for every
  $\gamma_G$ with `IsStronglyRegularPoint F K γG` and every `c` with
  `IsQuasiSplitChoice ... γH γG c`. Here $\Delta$ is a function
  $H(F)\times G(F)\to\mathbb C$. The number `ε` stands for $\varepsilon_L(V,\psi)$, and
  the Whittaker datum is the one given by the $F$-splitting `dsc` of $G_{sc}$ and
  $\psi$. Its Borel subgroup and generic character are the same for $G$ as for
  $G_{sc}$, because the unipotent radicals agree.
- `IsWhittakerNormalizedD ... v ε Δ` says
  $\Delta(\gamma_H,\gamma_G)=\varepsilon\,\Delta_{D,0}(\gamma_H,\gamma_G)$ for every
  strongly regular $\gamma_G$ and every `c` for which both `c` and `c.invChi` satisfy
  `IsQuasiSplitChoice`. The condition on `c.invChi` gives a value of $\Delta_{III_2}$
  for the χ-data $\chi^{-1}$.
- `IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ` is
  `IsInverseDatum D D'` together with `IsWhittakerNormalized` for `D'` and the same
  `ε`. The other fixed data are unchanged: $V$ does not depend on $s$, and the
  section `sH` of $\mathcal H$ is the same for both data, since they have the same
  group.
- The theorem `IsWhittakerNormalized.eq` says that two Whittaker normalized factors
  for the same `ε` agree at every pair with a strongly regular $\gamma_G$ and an
  admissible choice. The proof rewrites both values as $\varepsilon\,\Delta_0$ for
  that choice.

## Scope and what is not proved here

- The predicates take `ε` as an input. [WhittakerArtin](WhittakerArtin.md) gives
  `Whittaker.epsilon` for a supplied system of local constants over a p-adic field.
  KS 1999 p. 65 notes $\varepsilon_L(V,\psi)^2=\det V(-1)$ and
  $\varepsilon_L(V,\psi_a)=\det V(a)\,\varepsilon_L(V,\psi)$. This module
  does not prove these identities.
- The predicates constrain $\Delta$ only at pairs with a strongly regular $\gamma_G$
  and admissible choices. LS set $\Delta=0$ at pairs that are not related, and that
  convention is not imposed here.
- For nonzero `ε`, a function satisfying `IsWhittakerNormalized` exists if and only if $\Delta_0$ takes
  the same value for all admissible choices at each such pair. For strongly regular
  $\gamma_G$ on the Weil domain see `Weil.DeltaZeroIndependenceStatement`. The
  same holds for `IsWhittakerNormalizedD`, with $\Delta_{D,0}$ in place of
  $\Delta_0$.
- This module does not prove that $\Delta_\lambda$ depends only on the
  Whittaker datum (KS 1999 p. 65), or the explicit formula
  $\Delta'_0=(\Delta_I\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}$ of KS 2012 §5.5,
  which uses the hypercohomology form of $\Delta_{III}$.
- As in [the relative transfer factor](Relative.md), only nonarchimedean $F$ and the
  case where `D.group` is an L-group of $H$ are covered. The Langlands correspondence
  for tori and the reciprocity maps are the inputs `pair` and `art`.
