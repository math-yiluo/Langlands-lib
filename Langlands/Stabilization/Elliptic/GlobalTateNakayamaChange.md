# Changing the splitting level

The module `GlobalTateNakayamaChange` compares the evaluation construction of
`GlobalTateNakayamaLevel` at two finite Galois splitting fields
$F\subseteq E\subseteq L\subseteq\bar F$ of a torus $T$ over a number field $F$. Its main
result, `levelOfH1_change`, is the level-independence step in the construction of the
global Tate–Nakayama map of Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §2, (2.1.1): inflating from $E$ to $L$ does not change the class in
$H^1(F,T(\bar F\otimes\mathbb A_F)/T(\bar F))$ attached to a torsion element of the
coinvariants.

## Evaluation and enlarging the field

- `tensorInclusion` is $E\otimes_F\mathbb A_F\to L\otimes_F\mathbb A_F$;
  `adeleTensor_inclusion`, `tensorUnit_ideleInclusion` and
  `extendTensor_comp_tensorInclusion` show that it matches the inclusion of ideles
  $\mathbb A_E^\times\to\mathbb A_L^\times$ (`AdelicFunctoriality.ideleInclusion`) and that
  extending coefficients from $E$ through $L$ to $\bar F$ is extending them from $E$.
- `evaluate_ideleInclusion` and `adelicEvaluation_ideleInclusion`: evaluating the
  extension of a cocharacter (`cocharacterLattice.towerExtension`) at the included idele
  gives the same point as evaluating the cocharacter at the idele. The proof uses
  `cocharacterValue_towerExtension_algebra` from `GlobalTateNakayamaTower`.
- `resL` is restriction $\mathrm{Gal}(L/F)\to\mathrm{Gal}(E/F)$; `classInclusion` is the
  induced map $C_E\to C_L$ and `latInclusion` the extension of cocharacters
  $X_*(T_E)\to X_*(T_L)$, both equivariant along `resL`
  (`classInclusion_equivariant`, `latInclusion_equivariant`).
- `evalTensor_map`: evaluation commutes with
  $C_E\otimes X_*(T_E)\to C_L\otimes X_*(T_L)$.
- `inflateCocycle` inflates a one-cocycle from $\mathrm{Gal}(E/F)$ to $\mathrm{Gal}(L/F)$
  and pushes it forward to $C_L\otimes X_*(T_L)$; `levelClass_inflate` shows the evaluated
  class does not change.

## Classes and torsion coinvariants

- `levelOfH1 F T E hs` is the evaluation map
  $H^1(\mathrm{Gal}(E/F),C_E\otimes X_*(T_E))\to$ `TorusAdeleH1 F T`, defined on a chosen
  representative cocycle (`exists_H1π`); `levelOfH1_H1π` computes it on any cocycle and
  `levelOfH1_add` shows it is a homomorphism.
- `levelTorsion F T E` is the torsion subgroup of the coinvariants
  $X_*(T_E)_{\mathrm{Gal}(E/F)}$; `coinvariantsInclusion` and `torsionInclusion` are the
  maps induced by `latInclusion`.
- `torsionRestriction_apply_mk`: a fixed character of the lattice, restricted to the
  torsion of the coinvariants, takes at the class of $x$ the value at $x$.
  `torsion_eq_of_characters`: these restricted characters separate the torsion of the
  coinvariants (it is finite by `componentDuality`, so its complex characters separate
  points, and every character of it extends to a fixed character of the lattice).

## Level independence

`levelOfH1_change` takes two-cocycles $a_E$, $a_L$ of $\mathrm{Gal}(E/F)$, $\mathrm{Gal}(L/F)$
in the idele classes, related by the inflation identity with multiplier $m$ (the form of
`FundamentalClass.Inflation`), with $[a_L]$ of order $|\mathrm{Gal}(L/F)|$ and
$m\,|\mathrm{Gal}(E/F)|=|\mathrm{Gal}(L/F)|$, together with isomorphisms
$e_E$, $e_L$ from the torsion coinvariants to $H^1$ that are tensor class maps for $a_E$,
$a_L$ (`IsTensorClassMap`: the class of $\xi$ is represented by the norm-zero tensor
cocycle of any representative). It concludes

$$
\mathrm{levelOfH1}_L\big(e_L(\mathrm{torsionInclusion}\,\xi)\big)=\mathrm{levelOfH1}_E\big(e_E(\xi)\big).
$$

Proof. Choose a representative $x$ of $\xi$ and let $z_E$ be the norm-zero tensor cocycle
representing $e_E(\xi)$. Let $\xi'=e_L^{-1}[\mathrm{inflateCocycle}(z_E)]$, with
representative $x'$ and norm-zero cocycle $z_L$; then $z_L$ and the inflation of $z_E$ are
cohomologous. This is exactly the hypothesis of `character_eq_of_inflation` from
`GlobalTateNakayamaPairing`, applied with $\pi=$ `resL`, $\iota=$ `classInclusion` and
$\tau=$ `latInclusion` (the lattice $X_*(T_L)$ is free of finite rank because $T$ splits
over $L$). Hence every fixed character takes the same value at $x'$ and at the extension of
$x$, so `torsion_eq_of_characters` gives $\mathrm{torsionInclusion}\,\xi=\xi'$. Then
$e_L(\mathrm{torsionInclusion}\,\xi)$ is the class of the inflation of $z_E$, and
`levelClass_inflate` finishes the proof.
