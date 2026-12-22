# Proof: the nonidentity character in matrix coordinates

The module `Langlands.Stabilization.Elliptic.SL2.ComparisonProof` proves
[`Langlands.Stabilization.Elliptic.SL2.ComparisonStatement`](Comparison.md)
as the theorem `Langlands.Stabilization.Elliptic.SL2.normOne_comparison`.
The theorem `comparison_of_dual` derives `ComparisonStatement` from
[`DualStatement`](Dual.md), and `normOne_comparison` applies it to
`normOne_kottwitzGroup` of the module
[`Langlands.Stabilization.Elliptic.SL2.DualProof`](DualProof.md).
The helper lemmas are in the namespace
`Langlands.Stabilization.Elliptic.SL2.ComparisonProof`.

Fix a number field $F$, a quadratic intermediate field $E$ of
$\Omega=\overline F$ (`AlgebraicClosure F`) over $F$, a presentation $p$ of
$E$ as $F[\eta]/(\eta^2-d)$, a torus model $m$ for $d$, and a torus datum $D$
for $E$. Write $\Gamma_E$ for the fixing subgroup of $E$ in
$\operatorname{Gal}(\Omega/F)$. The choice `m.choice` has the norm-one torus
$T$ as its torus, and $\mathrm{SL}_2$ as derived group and as cover, with
identity maps. Write $T_1$ for its preimage torus. Given `DualStatement`, the
theorem `comparison_at` proves the six conclusions for every choice $a$ whose torus
is isomorphic to the norm-one torus and whose map $T_1\to T$ is an
isomorphism. `comparison_of_dual` applies it to `m.choice`, with the
identity isomorphism of tori.

## The preimage torus

* `isIso_scToTorus`: for `m.choice` the preimage torus is the pullback of
  the torus inclusion along the composite `𝟙 ≫ 𝟙` of the identity cover
  maps. The second projection of a pullback along an isomorphism is an
  isomorphism (`Limits.pullback_snd_iso_of_left_iso`), so `scToTorus` is an
  isomorphism. This uses only the definition of `TorusModel.choice`.
* `corootMap_bijective`: the base change of an isomorphism is an
  isomorphism, so composition with it is a bijection
  $X_*(T_1)\to X_*(T)$ of geometric cocharacters.
* `torusAction_ker`: this bijection is Galois-equivariant
  (`Choice.corootMap_galois`), so the Galois actions on $X_*(T)$ and on
  $X_*(T_1)$ have the same kernel.
* `subsingleton_atChoice`: the quotient of $X_*(T)$ by the image of the
  cocharacter map, the character module of the dual centre, is trivial.

## The embedding of the quadratic algebra

`embedding p` is the composite of the isomorphism $F[\eta]/(\eta^2-d)\simeq E$
of the presentation with the inclusion $E\subset\Omega$. By
`comp_embedding_eq_iff`, a Galois element fixes this embedding exactly when
it lies in $\Gamma_E$.

## Sign actions

`IsSign H ρ` says that $\rho$ is trivial on the subgroup $H$ and acts by $-1$
outside $H$.

* `IsSign.ker_eq`: if some $x_0$ satisfies $x_0\ne-x_0$, the kernel of a sign
  action is exactly $H$.
* `IsSign.equivariant`: every linear isomorphism between two sign actions
  for the same $H$ is equivariant.
* `isSign_of_coordinate`: an additive coordinate $M\simeq\mathbb Z$ that is
  preserved on $H$ and negated outside $H$ gives a sign action.
* `isSign_of_generator`: an action with kernel $H$ on a module with a
  generator $e(1)$ that is negated outside $H$ is a sign action.
* `symm_one_ne_neg`: in a module isomorphic to $\mathbb Z$, the preimage of
  $1$ is not its own negative.

## Galois kernels and the character correspondence

`DualStatement` for $a$ gives a trivial group of fixed characters of the dual
centre, $\mathfrak K(T/F)$ equal to the whole group of fixed characters of
$X_*(T_1)$, bijectivity of `torusToKottwitz`, $|\mathfrak K(T/F)|=2$, and,
for `embedding p`, a coordinate $w:X_*(T_1)\simeq\mathbb Z$ preserved by the
Galois elements that fix the embedding and negated by the others. By
`comp_embedding_eq_iff` the action on $X_*(T_1)$ is the sign action for
$\Gamma_E$. So its kernel is $\Gamma_E$ (`IsSign.ker_eq` with
$x_0=w^{-1}(1)$), and by `torusAction_ker` so is the kernel on $X_*(T)$.

The `SL2Coordinates` of $D$ give a generator $e_0:\mathbb Z\simeq M_H$ of the
character module of the dual endoscopic centre. They also give that the
kernel of its action is $\Gamma_E$ and that the generator is negated outside
$\Gamma_E$. So this action is the sign action for $\Gamma_E$ as well, and
$e=w^{-1}\circ e_0^{-1}:M_H\simeq X_*(T_1)$ is equivariant.

`corresponds_of` builds the isomorphism $j$ of `Corresponds` from such an
$e$ and the equality $\mathfrak K(T/F)=\top$. It composes three
isomorphisms:

* the identification of $\mathfrak K(T/F)$ with all fixed characters of
  $X_*(T_1)$;
* composition of characters with $e$ (`fixedDualCongr`), which maps fixed
  characters of $X_*(T_1)$ to fixed characters of $M_H$;
* the inverse of the evaluation coordinates of
  [`fixedCoordinates`](../../Coefficient/FixedCoordinates.md), which map
  $Z(\widehat H)^\Gamma$ to fixed characters of $M_H$.

The evaluation formula of `Corresponds` is the defining property of these
coordinates. A nonidentity $\kappa$ has a nonidentity image. The fixed
endoscopic centre is $\{1,s\}$ (`sl2Centres`), so the image is $s$.

## Localization kernels

`kerOneFacts` gives a trivial localization kernel for a finitely generated
character module whose Galois action factors through a cyclic group.

* Dual centre: the character module is finitely generated
  (`Choice.atChoice_finite`) and trivial (`subsingleton_atChoice`). So the
  action factors through a cyclic group
  (`SL2CoefficientProof.isCyclic_of_subsingleton_module`).
* Dual torus: $X_*(T)$ is finitely generated because $T$ splits over the
  separable closure. The kernel $\Gamma_E$ has index two, so the quotient is
  cyclic (`SL2CoefficientProof.isCyclic_of_ker`).

## Relative Tamagawa factors

`hasCoefficientFactors_of` uses `sl2Coefficient` for the datum $D$. It gives
kernel order one for the group, $|\operatorname{Out}|=2$, and Kottwitz
coefficient $1/4$.

* `CentreModel.tau` of the group is $1$: the character module of the group is
  trivial, so its fixed characters are trivial (`subsingleton_fixedDual`)
  and have one component (`card_components_of_subsingleton`). The kernel
  order is one.
* `CentreModel.tau` of the endoscopic group is $2$: the Kottwitz coefficient
  is $\tau_G\,\tau_H^{-1}\,|\operatorname{Out}|^{-1}=\tau_H^{-1}/2=1/4$.
* `tauOne` of the dual centre action is $1$: its fixed characters are trivial,
  so they have one component, and the localization kernel is trivial.
* `tauOne` of the dual torus action is $2$: the bijection `torusToKottwitz`
  and $|\mathfrak K(T/F)|=2$ give two fixed characters. Fixed characters form
  a Hausdorff group (`t2Space_fixedDual`), so a finite one is discrete and
  its component group is itself (`card_components_of_finite`). The
  localization kernel is trivial.
* $\iota(G,T_E)$ is the Kottwitz coefficient $1/4$ of $D$, which equals
  $|\mathfrak K(T/F)|^{-1}\,|\operatorname{Out}|^{-1}=2^{-1}\cdot2^{-1}$.

## Dependencies

The proof uses `DualStatement` only through `normOne_kottwitzGroup`. It uses
the Library theorems `sl2Centres`, `sl2Coefficient`, `fixedCoordinates` and
`kerOneFacts`, and the helpers `SL2CoefficientProof.kerOne_card_eq_one`,
`SL2CoefficientProof.isCyclic_of_ker` and
`SL2CoefficientProof.isCyclic_of_subsingleton_module`. It does not use the
realization statement of [`Realization`](Realization.md). The torus model enters only
through `TorusModel.choice`.
