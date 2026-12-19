# The centralizer of a maximal torus of the neutral fixed group

This module states, and does not prove, one proposition in the namespace
`Langlands.Endoscopy.Weighted`: `FixedTorusCentralizerStatement`, a form of
Steinberg's structure theorem for the fixed points of a semisimple
automorphism of a connected reductive group.

## Statement

**`FixedTorusCentralizerStatement`.** Let $K$ be a field of characteristic
zero and $G$ a connected reductive group over $K$
(`IsConnectedReductive G`). Let $\alpha$ be an automorphism of $G$ with
$\alpha^m = 1$ for some $m > 0$, and let $i : D \to G$ be a neutral
representative of the fixed subgroup of $\alpha$ (`IsConnectedFixed α i`,
module `Langlands.Endoscopy.Weighted.PrimeToFixed`): $D$ is connected and $i$
factors as an open immersion of $D$ into a group scheme that represents the
subgroup functor of $\alpha$-fixed points of $G$. Let $s : S \to D$ be a
maximal torus of $D$ (`IsMaximalTorus s`: $S$ is a torus, $s$ is a closed
subgroup, and $s$ factors isomorphically through every closed subtorus of $D$
through which it factors). Then there are a commutative group scheme $T$ over
$K$ and a maximal torus $t : T \to G$ (`IsMaximalTorus t`) such that $t$
represents the centralizer of $S$ in $G$: `torusCentralizer (s ≫ i)`, the
subgroup functor of points of $G$ commuting with every point of $S$ after
every base change, is `IsRepresentedBy t` (a monomorphism with this range).

In words: the centralizer in $G$ of a maximal torus of $(G^\alpha)^\circ$ is a
maximal torus of $G$.

## Source

R. E. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*,
Astérisque 255 (1999), source
`kottwitz-shelstad-1999-foundations-twisted-endoscopy`, §1.1, Theorem 1.1.A
(printed p. 13, PDF p. 18), which the authors attribute to R. Steinberg,
*Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
source `steinberg-1968-endomorphisms-linear-algebraic-groups`.

Kottwitz and Shelstad work with an automorphism $\theta$ of a connected
reductive group $G$ over a field $F$ of characteristic zero that is
quasi-semisimple: its restriction to the derived group is semisimple. In
characteristic zero this means that $\theta$ preserves a pair $(B, T)$ of a
Borel subgroup and a maximal torus in it (over an algebraic closure; they cite
Steinberg, Section 9, for this characterization). With $G^1$ the identity
component of the fixed points of $\theta$, part (3) says that every pair
$(B^1, T^1)$ of $G^1$ is $(B \cap G^1, T \cap G^1)$ for a $\theta$-stable pair
$(B, T)$ of $G$, and part (4) says that then $T = \mathrm{Cent}(T^1, G)$.

## How the statement follows from the source

The statement here is the $K$-rational form of parts (3) and (4). Let
$\bar K$ be an algebraic closure of $K$. The standard facts on algebraic
groups over a field used below are cited from J. S. Milne, *Algebraic groups*,
Cambridge Studies in Advanced Mathematics 170 (2017), source
`milne-2017-algebraic-groups`. In characteristic zero every affine algebraic
group is smooth (Cartier; Milne, Theorem 3.23, printed p. 71), so the group
schemes below are smooth and over $\bar K$ they are the algebraic groups of
Kottwitz and Shelstad.

1. *$\alpha$ is quasi-semisimple.* In characteristic zero an automorphism of
   finite order is semisimple, so it fixes a Borel subgroup and a maximal
   torus in it (Steinberg 1968, Theorem 7.5, printed p. 51). Hence
   $\alpha_{\bar K}$ preserves a pair of $G_{\bar K}$, and Theorem 1.1.A
   applies to it.
2. *$D_{\bar K}$ is $G^1$.* The subgroup functor of $\alpha$-fixed points of
   $G$ is represented by a closed subgroup scheme $C$ of $G$ (the equalizer of
   $\alpha$ and the identity), whose formation commutes with base change. The
   group $D$ is a connected open subgroup of $C$, hence its identity
   component, and the identity component commutes with extension of the base
   field (Milne, Proposition 1.34, printed p. 16). So $D_{\bar K}$ is the
   identity component $G^1$ of the fixed points of $\alpha_{\bar K}$.
3. *Parts (3) and (4).* A torus of a group variety over a field is maximal if
   and only if it is maximal after an extension of the base field (Milne,
   Theorem 17.82, printed p. 379). So $T^1 = S_{\bar K}$ is a maximal torus of
   $G^1$; it lies in a Borel subgroup $B^1$ of $G^1$. Part (3) gives an
   $\alpha_{\bar K}$-stable pair $(B, T)$ of $G_{\bar K}$ with
   $T^1 = T \cap G^1$, and part (4) gives $T = \mathrm{Cent}(T^1, G_{\bar K})$,
   a maximal torus of $G_{\bar K}$.
4. *Descent to $K$.* The subgroup functor `torusCentralizer (s ≫ i)` is the
   centralizer of $S$ in $G$ in the sense of Milne, Proposition 1.92 (printed
   p. 33): it is represented by a closed subgroup scheme $Z$ of $G$, whose
   formation commutes with extension of the base field (printed p. 34). Hence
   $Z_{\bar K} = \mathrm{Cent}(T^1, G_{\bar K}) = T$. So $Z$ is commutative and
   becomes a split torus over $\bar K$, which makes it a torus over $K$; its
   inclusion $t : Z \to G$ is a closed subgroup representing
   `torusCentralizer (s ≫ i)`; and $t$ is a maximal torus of $G$ by Milne,
   Theorem 17.82, since $Z_{\bar K}$ is maximal in $G_{\bar K}$.

The Lean statement asks for this $K$-rational form and allows every maximal
torus of $D$, not only a split one.
