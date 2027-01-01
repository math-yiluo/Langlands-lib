# Lifting a prescribed natural isomorphism across adjunctions

`Langlands.CategoryTheory.AdjunctionLift.Statement` combines the presentation,
mate and lifting criteria below. This file states them. Throughout, composition
is right to left. Lean writes $g\circ f$ as `f ≫ g`.

## Comparisons and the two squares

Let $i\dashv r$ and $i'\dashv r'$ have left adjoints
$i:B\to A$ and $i':B'\to A'$. Write $T=ri$ and $T'=r'i'$. For
$H=F,E:A'\to A$ take $H_b:B'\to B$ and fix natural isomorphisms

$$
\phi_H:iH_b\simeq Hi',\qquad \psi_H:rH\simeq H_b r'.
$$

`sigma φ ψ Y` is the component at $Y$ of
$\sigma_H=(\psi_H i')\circ(r\phi_H):TH_b\to H_b T'$.
Fix $\alpha:F_b\simeq E_b$. `IsLift φF ψF φE ψE α β` requires a natural
isomorphism $\beta:F\simeq E$ to satisfy both equations

$$
(\beta i')\circ\phi_F=\phi_E\circ(i\alpha),\qquad
\psi_E\circ(r\beta)=(\alpha r')\circ\psi_F.
$$

`Criterion` first asserts that such a lift implies `Intertwines φF ψF φE ψE α`,
namely

$$
(\alpha T')\circ\sigma_F=\sigma_E\circ(T\alpha).
$$

This implication needs only the four functors $i,r,i',r'$ and the displayed
comparisons. Substituting the right square into the left side and then using
the left square gives the equality. The second part of `Criterion` says that
if the comparison functor $K:A\to\operatorname{Alg}(T)$ is fully faithful
and both pairs satisfy `CounitCompat`, `Intertwines` gives a **unique** lift.
Uniqueness is relative to $\alpha$ and the comparison maps. The criterion
places no condition on an unrelated isomorphism $F\simeq E$.

## Mate and presentation tests

With units $\eta,\eta'$ and counits $\varepsilon,\varepsilon'$, `Mates`
identifies each of the following equations separately with
`mateEquiv a' a φ.hom = ψ.inv` for the two adjunctions `a` and `a'`.

* `CounitCompat` requires
  $H\varepsilon'_X\circ\phi_{H,r'X}\circ i(\psi_{H,X})=\varepsilon_{HX}$
  for every $X\in A'$.
* `UnitCompat` requires
  $\sigma_{H,Y}\circ\eta_{H_bY}=H_b(\eta'_Y)$ for every $Y\in B'$.

Thus there is only one mate condition per pair. The counit equation transports
the action $r\varepsilon_{HX}$ on $K(HX)$ through $\psi_{H,X}$ to
$H_b(r'\varepsilon'_X)\circ\sigma_{H,r'X}$. Naturality of $\alpha$ at
$r'\varepsilon'_X$ and `Intertwines` then make $\alpha_{r'X}$ an algebra
isomorphism in these coordinates. This explains why the relevant hypothesis
concerns maps between comparison algebras. Essential surjectivity of $K$ is
unnecessary.

`Presentation` gives full faithfulness of `Monad.comparison a` if each
$\varepsilon_X$ is a regular epimorphism. The presentation behind this test is
the coequalizer of $ir\varepsilon_X,\varepsilon_{irX}:irirX\rightrightarrows irX$
by $\varepsilon_X$, as in Mathlib's `LiftLeftAdjoint.counitCoequalizes`.
The test includes split epimorphic counits. It also applies whenever $r$ is
faithful and all epimorphisms in $A$ are regular (`IsRegularEpiCategory A`),
since faithfulness makes each counit epic. In particular it applies to exact
faithful right adjoints out of an abelian category. Here exactness can be
dropped. There is no hypothesis of faithfulness on $r'$.

All four categories have independent object and morphism universes. Taking
$A'=A$ and $B'=B$ recovers the endofunctor case. Identity adjunctions have
split counits, and no choice of an element of a product index set is required,
including for an empty product. For contravariant functors take instead
$A'=C^{\mathrm{op}}$, $B'=D^{\mathrm{op}}$. Given $s:C\to D$ left adjoint
to $j:D\to C$, take $i'=j^{\mathrm{op}}$, $r'=s^{\mathrm{op}}$ and the
opposite adjunction. Its unit comes from the counit of $s\dashv j$ and its
counit from the unit. The same `Criterion` then concerns functors
$C^{\mathrm{op}}\to A$ and $D^{\mathrm{op}}\to B$.

## Test on inversion

In the [cyclic group example](../../notes/aubert/natural-involutivity.md#what-a-lift-must-respect),
$r$ forgets the $C_3$-action and $i$ is free. The counit is surjective.
For the inversion twist, $[g]\otimes x$ goes to $[g^{-1}]\otimes x$ under
$\phi_F$, then to $g^{-1}x$ under the transported counit, exactly the action
of $g$ in the twist. The unit is preserved because inversion fixes $1$.
With identity base comparison and $E$ the identity, at $Y=\mathbb C$ the
two sides of `Intertwines` send $[g]\otimes 1$ to $[g^{-1}]\otimes 1$ and
$[g]\otimes 1$ respectively. These are distinct for a generator. Thus the
mate and presentation tests pass but the required square fails. This is a
mathematical check of the hypotheses, with no formalization of $C_3$ here.

## Origin and scope

This is an independent categorical criterion derived from the [two lift
squares](../../notes/aubert/natural-involutivity.md#what-a-lift-must-respect),
Mathlib's `mateEquiv`, `Monad.comparison` and the counit coequalizer.
The motivating comparisons appear in Cheng and Kaletha, *The Aubert and
Bernstein involutions for disconnected groups*, arXiv:2607.10660v1,
`cheng-kaletha-2607-10660-v1`, folder SHA-256
`9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
file `2607.10660.tex`, SHA-256
`fc746ea76fb5e30e7379ddaf477663d87598b16d8b6e2e133bb7a05296175f22`,
proof of Proposition 3.8.3 (`pro:dhctr`, lines 1342–1373), with a
contravariant application at lines 1401–1409. The first passage gives the
orientations of the four comparison isomorphisms and refers elsewhere for
the lifting lemma. The monad square and the sufficient hypotheses here are
independently specified. No result from the referenced separate works is
assumed, and no representation-specific check of the square is asserted.
