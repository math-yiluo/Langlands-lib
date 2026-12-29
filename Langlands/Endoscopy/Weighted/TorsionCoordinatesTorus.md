# A maximal torus of the connected centralizer through a torsion point

This module proves the geometric input of
[`TorsionCoordinatesStatement`](TorsionCoordinates.md). Let $F$ be a
nonarchimedean local field of characteristic zero, $\bar F$ its separable
closure, and $H$ a connected reductive $F$-group. Let $\varepsilon\in
H(\bar F)$ have finite order prime to the residue characteristic.
Suppose an $F$-automorphism $\alpha$ of $H$ acts on
$H(\bar F)$ by conjugation by $\varepsilon$. Let $j\colon E\to H$ be the
connected fixed group of $\alpha$, with a reductive integral model $M$ of
$E$. The proof constructs a maximally split maximal torus of $E$ that is also
a maximal torus of $H$ containing $\varepsilon$. The key input is
`fixedTorusCentralizer`, the centralizer assertion from Steinberg's
description of the fixed group of a semisimple automorphism.

## Points and endomorphisms

- `ext_points` shows that over an algebraically closed field two endomorphisms of a
  connected reductive group that agree on rational points are equal. The
  group is smooth, hence reduced (`isReduced_of_smooth_over_field`), so
  `hom_ext_rationalPoints` applies.
- `ext_geometric` shows that over a field $F$ of characteristic zero two
  endomorphisms of a connected reductive group that agree on
  $\bar F$-points are equal. After base change to $\bar F$ they agree on
  rational points by `baseChangeCoeffEquiv_map`, hence agree by
  `ext_points`. Base change along $\operatorname{Spec}\bar F\to
  \operatorname{Spec}F$ is faithful because the map is fpqc
  (`fieldExtension_fpqc`).
- `baseChange_eq_innerIso` shows that an endomorphism acting on $\bar F$-points by
  conjugation by $k$ becomes, after base change to $\bar F$, the inner
  automorphism `innerIso` of the rational point corresponding to $k$. This
  is checked on rational points with `rationalPoints_map_innerIso`.

## The unramified splitting

`split_unramified` shows that a torus $T$ with a reductive integral model $Q$
splits over the maximal unramified extension `inertiaFixedField F`. The model
is commutative (`IntegralModel.isCommMonObj_group`), so it is a relative
torus by `relativeTorus_of_commutative_reductive`, and its special fibre is a
torus. Then
`IntegralModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified`
gives a split torus mapping isomorphically onto $T$ over the maximal
unramified extension.

## The torus

`exists_torus` returns that $E$ is connected reductive, together with a torus
$T$, an inclusion $t\colon T\to E$ and an integral model $T_N$ of $T$.
The proof constructs $t$ inside $E$ and then identifies its image in $H$
with the centralizer of that image.

1. `DiagramTorsion` gives $n>0$ with $\varepsilon^n=1$. By induction $\alpha^m$
   acts on $H(\bar F)$ by conjugation by $\varepsilon^m$, so
   `ext_geometric` gives $\alpha^n=1$.
2. `FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed` makes $E$
   connected reductive, and
   `FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed` gives
   $\alpha\circ j=j$.
3. `reductiveModelTorus` gives the maximally split maximal torus $t$ of $E$
   with its reductive model $T_N\to M$.
4. `fixedTorusCentralizer` represents the centralizer of $j\circ t$ in $H$
   by a maximal torus $c_C\colon C\to H$.
5. Over $\bar F$, $\alpha$ is the inner automorphism by $\varepsilon$
   (`baseChange_eq_innerIso`). It fixes $j\circ t$, so $\varepsilon$
   lies in the centralizer (`mem_torusCentralizer_base_iff`). Since the
   centralizer commutes with base change (`torusCentralizer_baseChange`),
   $\varepsilon$ is the image of a $\bar F$-point $y_0$ of $C$.
6. On the commutative group $C$, conjugation by $y_0$ is trivial
   (`FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm`). With
   `IntegralModel.innerIso_hom_comp_rational` this gives
   $\alpha\circ c_C=c_C$ after base change to $\bar F$, hence over $F$.
7. $C$ is connected and fixed by $\alpha$, so
   `FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed` lifts $c_C$
   through $j$ to $c'\colon C\to E$. The map $c'$ is a closed immersion
   because $c_C=j\circ c'$ is one and $j$ is separated. The torus $T$ factors as $s\colon T\to C$
   through the centralizer, and $c'\circ s=t$ because $j$ is a monomorphism.
   Maximality of $t$ in $E$ makes $s$ an isomorphism. So $j\circ t=c_C\circ
   s$ is a maximal torus of $H$ (`IsMaximalTorus.iso_comp`), and
   $\varepsilon$ is the image of $s^{-1}(y_0)$.
