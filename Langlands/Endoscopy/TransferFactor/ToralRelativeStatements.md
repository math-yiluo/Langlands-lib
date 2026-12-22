# Relative transfer factors with the correspondence restricted to tori

Module `Langlands.Endoscopy.TransferFactor.ToralRelativeStatements`.

The two structures and four statements below belong to the namespace
`Langlands.Endoscopy.TransferFactor.Toral`. They use `cocharacterMap` and
`IsStronglyRegularPoint` from [the relative factor statements](RelativeStatements.md).

This module states, for a quasi-split group $G$ over a nonarchimedean local field $F$,
the first properties of the factor
$\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$ and of the relative
factor $\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)
=\Delta_0(\gamma_H,\gamma_G)/\Delta_0(\bar\gamma_H,\bar\gamma_G)$. Both are defined in
`Langlands.Endoscopy.TransferFactor.Relative` (`deltaZero`, `IsRelativeFactorValue`).

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), Theorem 3.7.A with the remark after its proof (p. 29),
Lemma 4.1.A and Lemma 4.1.C.

The module proves nothing. Each statement is a closed `Prop` that quantifies over all
the data.

## Definitions

- `cocharacterMap F K f` is the map $X_*(T_K)\to X_*(T'_K)$ of cocharacter lattices
  induced by a homomorphism $f:T\to T'$ of commutative group schemes over $F$. It is
  composition with the base change of $f$ to $K$.
- `IsTorusCorrespondence F K q art pair` lists the properties of the input `pair`
  (the Langlands correspondence for tori: a character of $T(F)$ for each 1-cochain
  of $W$ in $\hat T$) and `art` (the reciprocity maps $W_{+\alpha}\to K^\times$ of
  local class field theory) that LS use in §3.5. The family `pair`
  (`TorusPairingFamily`) is indexed by all commutative group schemes $T$ over $F$,
  but each of the three fields applies only to tori. Each has the premise
  `IsTorus T.toGrp`, and `natural` also has `IsTorus T'.toGrp`. Here
  `Langlands.GroupScheme.IsTorus` says that the group scheme becomes a split torus
  after base change to some field extension of $F$.
  - `pairing`: for every $T$ with `IsTorus T.toGrp`, `pair T` satisfies
    `IsTorusPairing`, from `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`. Cocycles
    give characters, multiplicatively in the cocycle, and coboundaries give the
    trivial character.
  - `natural`: for all $T$, $T'$ with `IsTorus T.toGrp` and `IsTorus T'.toGrp`,
    functoriality in homomorphisms $f:T\to T'$ over $F$ (Borel, *Automorphic
    L-functions*, §9). The character attached to the pulled-back cocycle
    $\hat f\circ c$ is the character attached to $c$, composed with $f:T(F)\to T'(F)$.
  - `orbit`: for every $T$ with `IsTorus T.toGrp`, the value of `pair T` on the
    cocycle of LS (2.5) attached to one orbit.
    This is `orbitCochain` built from $\zeta_\alpha\circ$`art` on $W_{+\alpha}$, as in
    `Langlands.Endoscopy.TransferFactor.ChiEmbedding`. If $\alpha$ is asymmetric, the
    value at $\gamma\in T(F)$ is $\zeta_\alpha(\alpha(\gamma))$. If $\alpha$ is
    symmetric and $\zeta_\alpha$ is trivial on $F_{\pm\alpha}^\times$, the value is
    $\zeta_\alpha(d)$ for any $d\in F_\alpha^\times$ with $\alpha(\gamma)=d/\tau(d)$.
    These are the two evaluations in the proof of LS Lemma 3.5.A (pp. 27–28). LS
    derive them from functoriality, restriction of scalars and the correspondence
    for $\mathbb G_m$. Here they are listed as properties.
- `IsStronglyRegularPoint F K γG` says that the centralizer of $\gamma_G$ in $G(K)$ is
  $T(K)$ for some maximal torus $T$ of $G$ over $F$ (`IsMaximalTorus`). This is LS's
  condition (regular semisimple with connected centralizer), stated on $K$-points.
- `IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH` collects the
  conditions that LS §§1–3 put on the fixed data:
  - $q:W\to\Gamma$ is surjective;
  - $G$ and $H$ are connected reductive (`IsConnectedReductive`);
  - `dG`, `dH` and the splitting `dsc` of $G_{sc}$ are $F$-splittings
    (`IsRationalSplitting`);
  - `pair` and `art` satisfy `IsTorusCorrespondence`;
  - `s₀` is the section of ${}^LG=$ `L.group` that preserves a Γ-splitting of $\hat G$.
    The torus `jG` of that splitting makes $\hat G$ dual to $G$
    (`IsLGroupSplitting`, from `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`);
  - `jG` and `jH` correspond under `ℓ`, with $\xi(\hat B_H)\subseteq\hat B$
    (`IsCompatibleDualTori`);
  - `sH` is the section of $\mathcal H=$ `D.group` that preserves a Γ-splitting
    of $\hat H$ with torus `jH`. This makes $\mathcal H$ the L-group of $H$.

## Statements

All four statements quantify over $F$ (nonarchimedean local, with separable closure
$K$), the Weil-type group $W$ with $q:W\to\Gamma$, the L-group `L` of $G$, an endoscopic
datum `D`, the groups $G$ and $H$, the simply connected cover datum `a₀` with its
splitting `dsc`, the splittings `dG`, `dH`, the map `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH`
and an absolute value `v` of $F$ (used in $\Delta_{IV}$). Each assumes
`IsQuasiSplitTransferData`.

- `DeltaZeroIndependenceStatement` (LS Theorem 3.7.A, with the remark "the factor
  $\Delta_0(\gamma_H,\gamma_G)$ is independent of these choices" after its proof). Fix a
  strongly regular $\gamma_G$ and a point $\gamma_H$. Let `c` and `c'` be two
  admissible sets of choices for $(\gamma_H,\gamma_G)$ (`IsQuasiSplitChoice`): the
  admissible embedding, a-data, χ-data, Borel subgroups and Γ-splittings. Then
  `deltaZero` takes the same value at `c` and `c'`.
- `RelativeFactorIndependenceStatement` (LS Theorem 3.7.A). For strongly regular
  $\gamma_G$ and $\bar\gamma_G$, any two values $r$, $r'$ of the relative factor
  (`IsRelativeFactorValue`, which allows any admissible choices for the two pairs)
  are equal.
- `RelativeFactorTransitivityStatement` (LS Lemma 4.1.A). For strongly regular
  $\gamma_G^1,\gamma_G^2,\gamma_G^3$,
  $\Delta(\gamma_H^1,\gamma_G^1;\gamma_H^2,\gamma_G^2)\,
  \Delta(\gamma_H^2,\gamma_G^2;\gamma_H^3,\gamma_G^3)
  =\Delta(\gamma_H^1,\gamma_G^1;\gamma_H^3,\gamma_G^3)$ for any values of the three
  relative factors.
- `DeltaZeroConjugacyStatement` (LS Lemma 4.1.C, quasi-split case). Fix a strongly
  regular $\gamma_G$. Suppose $\gamma_H'$ is stably conjugate to $\gamma_H$, that is
  $\gamma_H'=h\gamma_Hh^{-1}$ in $H(K)$, and $\gamma_G'=g\gamma_Gg^{-1}$ with
  $g\in G(F)$. Then `deltaZero` at admissible choices for $(\gamma_H,\gamma_G)$ equals
  `deltaZero` at admissible choices for $(\gamma_H',\gamma_G')$.

## Scope

- Only quasi-split $G$ is covered, as in `Relative`. The inner-form factor with
  $\mathrm{inv}(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)\in H^1(F,U)$ (LS §3.4) is
  not formalized. Corollary 4.1.B is not stated separately, and the invariance under
  automorphisms of the endoscopic datum is not stated.
- The absolute value `v` used in $\Delta_{IV}$ is arbitrary, while LS use the normalized
  absolute value of $F$. The arguments of LS do not use the normalization: for any `v`,
  the value of $\Delta_{IV}$ does not depend on the choices.
- The properties in `IsTorusCorrespondence` are assumptions on the input `pair`. They
  are the properties of the Langlands correspondence for tori that the proofs in LS
  use. The Library does not construct the correspondence.
- The premises `IsTorus` in the three fields are necessary. Without them, the fields
  contradict each other at $T=\mu_4$ over a field $F$ of characteristic $\ne 2$. The
  cocharacter lattice of $T_K$ is $0$, so there is one cochain, and `pairing` makes
  `pair T` trivial on it. The generator $\alpha$ of $X^*(T_K)\cong\mathbb Z/4$ is
  asymmetric, with $W_{+\alpha}=W_{\pm\alpha}=W$. So `orbit` at $\gamma=-1\in\mu_4(F)$
  gives $1=\zeta_\alpha(\alpha(\gamma))=\zeta_\alpha(-1)$, which fails for a character
  $\zeta_\alpha$ of $K^\times$ with $\zeta_\alpha(-1)=-1$.
- The statements do not assert that admissible choices exist. Independence and
  transitivity are stated for the values that exist.
