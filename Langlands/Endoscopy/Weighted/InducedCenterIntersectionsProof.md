# Proof of the centre intersections for the twisted induced dual groups

`Langlands.Endoscopy.Weighted.inducedCenterIntersections` proves
[`InducedCenterIntersectionsStatement`](InducedCenterIntersections.md) for every based datum
$D$ and every group $\Gamma$. The statement formalizes the three intersections of
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, p. 168
(`waldspurger-2009-twisted-weighted-fl`). The Lean proof first proves the general restriction
of centrality, which is the first conjunct, and then obtains the three intersections as three
instances of it. The hypothesis `PlacedInduction.Twisted.ambient` is not used.

## Notation

For a placed dual group $A$ (a `PlacedDual D Γ`) write $\iota_A$ for
`A.placement.inclusion`, $\tau_A$ for the torus map `A.placement.onTorus`, $s_A$ for
`dualSection A.datum` and $\sigma_A$ for the action `dualAction A.datum (A.action σ).val`
of $\sigma\in\Gamma$. Then $Z_A=\tau_A(Z(\widehat A))$ is `A.center`,
$Z_A^\Gamma=\tau_A(Z(\widehat A)^\Gamma)$ is `A.fixed` and $T_A$, the image of $\tau_A$, is
`A.torus`.

## Auxiliary lemmas

- `dualNeutral_le`: `dualNeutral D S` is by definition the image of a subgroup of $S$ under
  `S.subtype`, so it is contained in $S$.
- `PlacedDual.onTorus_injective`: $\tau_A$ pulls complex characters back along the surjective
  lattice map `A.placement.characters`, so it is injective.
- `PlacedDual.mono_of_comp_inclusion`: if $f\gg\iota_A=\iota_B$, the underlying morphism of
  $f$ over $\operatorname{Spec}\mathbb C$ is a monomorphism. Indeed $\iota_B$ is a closed
  immersion, hence a monomorphism over the base (`IsClosedSubgroup.mono_overHom`), and the
  first factor of a monomorphism is a monomorphism.
- `PlacedDual.mem_dualCentre_of_liesIn`: let $B$ lie in $A$ through $f$, let $x$ lie in
  `dualCentre A.datum` and let $\tau_A(x)=\tau_B(y)$. Then $y$ lies in `dualCentre B.datum`.
  The torus compatibility `DualPlacement.torus` of both placements identifies
  $s_B(y)\gg f\gg\iota_A$ and $s_A(x)\gg\iota_A$ with the section of $\tau_A(x)$ in the ambient
  group. Cancelling the closed immersion $\iota_A$ gives $s_B(y)\gg f=s_A(x)$. By
  `Ngo.dualCentre_map`, $s_A(x)$ is a section of the scheme-theoretic centre of $\widehat A$:
  after every base change $a$ to a test scheme $T'$ it commutes with every $T'$-point. For a
  $T'$-point $h$ of $\widehat B$, composing $(a\gg s_B(y))\,h$ and $h\,(a\gg s_B(y))$ with the
  group homomorphism $f$ (`MonObj.mul_comp`) gives $(a\gg s_A(x))(h\gg f)$ and
  $(h\gg f)(a\gg s_A(x))$, which are equal. Since $f$ is a monomorphism, the two products are
  equal, so $s_B(y)$ is a section of the centre of $\widehat B$. Now `Ngo.dualCentre_map` for
  $B$ and the injectivity `Ngo.dualSection_injective` put $y$ in `dualCentre B.datum`.
- `PlacedDual.LiesIn.trans` composes two factorizations.
- `PlacedDual.liesIn_of_isInduced`: if `A.placement.IsInduced B.placement θ s`, the definition
  `DualPlacement.IsInduced` supplies a closed subgroup `j : C ⟶ complexDual B.datum` and an
  isomorphism `e` from `complexDual A.datum` to `identityComponent C` with
  `e.hom ≫ identityComponentι C ≫ j ≫ B.placement.inclusion = A.placement.inclusion`. So the
  morphism `e.hom ≫ identityComponentι C ≫ j` shows that $A$ lies in $B$.

## The restriction of centrality

`PlacedDual.center_inf_fixed` shows that if $B$ lies in $A$ and `A.AgreesOnCenter B`, then
$$
 Z_A\cap Z_B^\Gamma=Z_A^\Gamma\cap T_B.
$$

For $\subseteq$, let $t=\tau_A(x)=\tau_B(y)$ with $x$ central in $\widehat A$ and $y$ central
and $\Gamma$-fixed in $\widehat B$. Then $t\in T_B$. For $\sigma\in\Gamma$ the agreement on
centres gives $\tau_A(\sigma_A x)=\tau_B(\sigma_B y)=\tau_B(y)=\tau_A(x)$, so $\sigma_A x=x$ by
injectivity of $\tau_A$, and $t\in Z_A^\Gamma$.

For $\supseteq$, let $t=\tau_A(x)=\tau_B(y)$ with $x$ central and $\Gamma$-fixed in
$\widehat A$. Then $t\in Z_A$, and $y$ is central in $\widehat B$ by
`mem_dualCentre_of_liesIn`. For $\sigma\in\Gamma$,
$\tau_B(\sigma_B y)=\tau_A(\sigma_A x)=\tau_A(x)=\tau_B(y)$, so $\sigma_B y=y$ by injectivity
of $\tau_B$, and $t\in Z_B^\Gamma$.

## The three intersections

Let `P : PlacedInduction D Γ X` satisfy `P.Twisted` and put
$T=$ `dualNeutral D (twistFixed D P.θ)`, so that $T$ lies in `twistFixed D P.θ` by
`dualNeutral_le`.

- `P.initial` and `liesIn_of_isInduced` show that $\widehat{M'}$ lies in $\widehat M$, and
  `P.levi` with `LiesIn.trans` shows that it lies in $\widehat G$. For a lift $q$, its defining
  property gives $z$ in `X.fixedM` with $sz$ representing $q$, and `P.induced q z` with
  `liesIn_of_isInduced` shows that $\widehat{G[s']}$, that is `P.Gs q`, lies in $\widehat G$.
- The restriction of centrality with the agreements `actionM`, `actionGM'` and `actionG q`,
  followed by the torus identifications `torusM` and `torusG q`, gives
  $$
   Z_M\cap Z_{M'}^\Gamma=Z_M^\Gamma\cap T,\qquad Z_G\cap Z_{M'}^\Gamma=Z_G^\Gamma\cap T,\qquad
   Z_G\cap Z_{G[s']}^\Gamma=Z_G^\Gamma\cap T.
  $$
- Rewriting with `Twisted.M`, `Twisted.G`, `fixM'`, `fixGs q`, `fixM` and `fixG`, and using
  $Z^\Gamma\cap$ `twistFixed D P.θ` $\cap\,T=Z^\Gamma\cap T$, the first two identities become
  `X.M ⊓ X.M' = X.fixedM ⊓ T` and `X.G ⊓ X.M' = X.fixedG ⊓ T`. The second and third identities
  have the same right side, which gives `X.G ⊓ X.induced q = X.G ⊓ X.M'` for every lift $q$.
