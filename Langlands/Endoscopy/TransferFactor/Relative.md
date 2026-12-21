# The relative transfer factor for quasi-split groups

This module defines the relative transfer factor of Langlands–Shelstad, *On the
definition of transfer factors* (Math. Ann. 278, 1987), §3.7, for a quasi-split group
$G$ over a nonarchimedean local field $F$. Here $K$ is a separable closure of $F$, and
the endoscopic datum is the Library's `EndoscopicDatum L aL` over a matrix L-group
`L : TwistedMatrixLGroup W` (module `Langlands.Endoscopy.Data.Basic`). It combines
the terms defined in the following modules:

- `deltaI` of `Langlands.Endoscopy.TransferFactor.SplittingInvariant`;
- `deltaIIOf` and `deltaIVOf` of `Langlands.Endoscopy.TransferFactor.MaximalTorus`;
- `deltaIIIOne` of `Langlands.Endoscopy.TransferFactor.Invariant`;
- `deltaIIITwo` of `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`.

Admissible embeddings are those of `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`.

## The definition in LS §3.7

Fix a pair $(\bar\gamma_H,\bar\gamma_G)$ and specify $\Delta(\bar\gamma_H,\bar\gamma_G)$
arbitrarily. Then
$\Delta(\gamma_H,\gamma_G)=\Delta(\bar\gamma_H,\bar\gamma_G)\,\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$.
When $G$ is quasi-split, set
$$\Delta_0(\gamma_H,\gamma_G)=\Delta_I\,\Delta_{II}\,\Delta_{III_1}\,\Delta_{III_2}\,\Delta_{IV}(\gamma_H,\gamma_G).$$
Then
$$\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)=\Delta_0(\gamma_H,\gamma_G)/\Delta_0(\bar\gamma_H,\bar\gamma_G).$$
Each term is computed from auxiliary choices for its pair: an admissible embedding
$T_H\to T$, $a$-data, χ-data, and Borel subgroups $B_H\supset T_H$, $B\supset T$. Only
$\Delta_I$ depends on the choice of an $F$-splitting of $G$, and that dependence
cancels in the quotient. Theorem 3.7.A states that the relative factor does not depend
on the admissible embeddings, $a$-data or χ-data.

## Definitions

- `choiceWithTorus a i hi` replaces the maximal torus of the choice `a` (a maximal
  torus and a simply connected cover $G_{sc}$ of the derived group) by $i\colon T\to G$
  and keeps the cover. So one $F$-splitting of $G_{sc}$ serves the tori of both pairs.
- `TorusPairingFamily F K W` is the type of families, indexed by the tori $T$ over $F$,
  of maps from functions $W\to\hat T$ to characters of $T(F)$. The Library gives no
  commutative group structure on $T(F)$, so the characters are taken on the
  abelianization of $T(F)$, which is $T(F)$ itself. This is the shape of the Langlands
  correspondence $H^1(W_F,\hat T)\to\operatorname{Hom}(T(F),\mathbb C^\times)$.
- `QuasiSplitChoice F K L G H` collects the choices for one pair:
  - the maximal tori $T\subset G$ and $T_H\subset H$, the embedding $f\colon T_H\to T$,
    and the point $\delta_H\in T_H(F)$;
  - $a$-data, and χ-data in two forms: characters $\chi_\alpha$ of $F_\alpha^\times$
    for $\Delta_{II}$, and characters of $W_{+\alpha}$ for $\Delta_{III_2}$;
  - $s_T\in\hat T$;
  - the root datum of $(G_K,T_K)$ and the roots of $T_H$ transported to $T$, with bases
    (the Borel subgroups $B$ and $B_H$);
  - the embedding $j$ of $\hat T$ in $\hat G$ and the simple root homomorphisms of the
    Γ-splittings of `L.group` and `D.group` used for $\Delta_{III_2}$.

  `QuasiSplitChoice.image` is $\gamma=f(\delta_H)\in T(F)$.
- `IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c` says that `c`
  consists of admissible choices for the pair $(\gamma_H,\gamma_G)$. Three inputs are
  fixed for all pairs, as in LS:
  - `jH` identifies a maximal torus of $\hat H=$ `D.dual` with the dual of the torus of
    the pinning `dH`. This is the datum that makes $\hat H$ a dual group of $H$.
  - `s₀` is the section $w\mapsto 1\rtimes w$ of ${}^LG=$ `L.group`.
  - `sH` is the section of $\mathcal H=$ `D.group` that makes it the L-group ${}^LH$,
    so that $\xi$ is the inclusion.

  The conditions are:
  - `dG` and `dH` are $F$-splittings, and $f$ is an admissible embedding
    (`IsAdmissibleEmbedding`);
  - $i_H(\delta_H)=\gamma_H$;
  - the $a$-data satisfy `IsADatum` and the χ-data satisfy `IsChiDatum`;
  - the Weil-side χ-data are the composites $\chi_\alpha\circ\mathrm{art}_\alpha$ on
    $W_{+\alpha}$, where `art` gives the reciprocity map of the subgroup
    $W_{+\alpha}=W_{F_\alpha}$;
  - the root datum is that of $(G_K,T_K)$ (`IsRootDatumOf`), and the roots and
    coroots of $T_H$ are among those of $T$ with the same pairing
    (`IsRootSubpairing`). They are exactly the roots coming from $H$ through $f$
    (`rootFinsetFrom`);
  - $j$ is the embedding attached to $f$ (LS §3.1). It is the dual
    $\hat T\cong\hat T_H$ of $f$, followed by `jH`, where $T_H$ is identified with
    the pinned torus of $H$ by an isomorphism $e_H$ given by conjugation by some
    $h_H\in H(K)$ (`IsConjugatingIso`, `cocharacterTransport`);
  - $j(s_T)=s$. With the previous condition, this makes $s_T$ the image of $s$ under
    $\hat T_H\cong\hat T$, as in LS §3.1;
  - $\Delta_I$, $\Delta_{III_1}$ and $\Delta_{III_2}$ have values for these choices
    (`IsDeltaIValue` with the $F$-splitting `dsc` of $G_{sc}$, `IsDeltaIIIOneValue`,
    `IsDeltaIIITwoValue`).

  The condition for $\Delta_{III_1}$ includes the existence of
  $\operatorname{inv}(\gamma_H,\gamma_G)$: $f(\delta_H)$ is conjugate to $\gamma_G$
  under $G_{sc}(K)$. This says that $\gamma_H$ is an image of $\gamma_G$. The condition
  for $\Delta_{III_2}$ includes the Γ-splittings with the sections `s₀` and `sH`,
  with the same $j$ for `L.group` and `D.group`, and the χ-data L-embeddings.
- `deltaZero D q a₀ dsc pair s₀ sH v γG c` is
  $\Delta_I\,\Delta_{II}\,\Delta_{III_1}\,\Delta_{III_2}\,\Delta_{IV}$ for the choices
  `c`, with $\Delta_{IV}$ computed from the absolute value `v` of $F$.
- `IsRelativeFactorValue ... γH γG γH' γG' r` says that
  $r=\Delta_0(\gamma_H,\gamma_G)/\Delta_0(\bar\gamma_H,\bar\gamma_G)$ for some admissible
  choices for the two pairs.
- `IsTransferFactorAt ... Δ γH' γG'` says that
  $\Delta(\gamma_H,\gamma_G)=\Delta(\bar\gamma_H,\bar\gamma_G)\,\Delta_0(\gamma_H,\gamma_G)/\Delta_0(\bar\gamma_H,\bar\gamma_G)$
  for all pairs and all admissible choices for both pairs.

## Scope and what is not proved here

- Only quasi-split $G$ is treated. For an inner form, LS replace the quotient of the
  $\Delta_{III_1}$ terms by a pairing of a class in $H^1(F,U)$ with an element of
  $\pi_0(\hat U^\Gamma)$, where $U=(T_{sc}\times\bar T_{sc})/Z_{sc}$ (LS §3.4). That
  case is not formalized here.
- The Langlands correspondence for tori enters as the input `pair`, constrained only
  through `IsTorusPairing` inside `IsDeltaIIITwoValue`. The reciprocity maps of
  local class field theory enter as the input `art`, with no condition. With the
  actual correspondences as inputs, the definitions are those of LS.
- The $F$-splitting `dsc` of $G_{sc}$ used in $\Delta_I$ and the splitting `dG` of $G$
  used for admissible embeddings are separate inputs. LS use one $F$-splitting of
  $G^*$ and the splitting of $G_{sc}$ it determines. The definitions do not assume
  that $G$ is connected reductive.
- The fixed sections matter. Two sections that preserve the same Γ-splitting differ
  by a 1-cocycle of $W$ in the centre. Changing `s₀` or `sH` by such a cocycle
  multiplies $\Delta_{III_2}$ by the character of $T(F)$ attached to the cocycle, so the
  sections are inputs and are not part of the choices.
- Only the case where `D.group` is an L-group of $H$ is covered, because
  `IsDeltaIIITwoValue` has witnesses only then. LS's passage to a z-extension of $H$
  is not formalized.
- Theorem 3.7.A (the relative factor does not depend on the choices) is not proved
  here. Nor is the fact that admissible choices exist for every pair with
  $\gamma_H$ a strongly $G$-regular image of $\gamma_G$. The definitions also do not
  impose strong regularity on the points.
