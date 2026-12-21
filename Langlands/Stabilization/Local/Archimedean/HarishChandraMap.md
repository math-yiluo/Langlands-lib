# Harish-Chandra's map for a regular twist of a Cartan subalgebra

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.1.4–IX.1.5, printed pp. 986–989 (PDF pp. 426–429): the
space $\mathfrak q$ and the term $D^{\widetilde G}_\star$ of IX.1.4, and the
map $\Gamma_\gamma$ of IX.1.5 (1) with the isomorphism stated just after it.
The identifier is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
Mœglin and Waldspurger attribute the isomorphism to Harish-Chandra (their
reference [37], Lemma 22, which treats the untwisted case); their remark
IX.1.5 (3) says that the extension to the twisted case is immediate. This
file does not rely on Harish-Chandra's paper.

## Setting

Let $\mathfrak g$ be a finite-dimensional complex Lie algebra and
$\mathfrak h\subset\mathfrak g$ a split Cartan subalgebra in the sense of
`Langlands.Algebra.HarishChandra.IsSplitCartan`: $\mathfrak h$ is abelian,
$\mathfrak g$ is the sum of the weight spaces of $\mathfrak h$, the zero
weight space is $\mathfrak h$, and the root structure is that of a reductive
Lie algebra. In Mœglin–Waldspurger, $\mathfrak g$ is the Lie algebra of $G$
over $\mathbb C$ and $\mathfrak h=\mathfrak t$ is the Lie algebra of the
maximal torus $T$ of a twisted maximal torus $\widetilde T$.

- `rootSubmodule H` is the sum $\mathfrak q$ of the nonzero weight spaces.
  For a reductive $\mathfrak g$ this is the span of the nilradicals of a Borel
  subalgebra $\mathfrak b\supset\mathfrak h$ and of its opposite, which is
  how Mœglin–Waldspurger define $\mathfrak q$ on p. 987. Then
  $\mathfrak g=\mathfrak h\oplus\mathfrak q$.
- `symmetricTensors M` is the span of the tensor powers
  $x\otimes\cdots\otimes x$ ($x\in M$) in the tensor algebra
  $\mathrm{Tens}(M)$, including $1$. In characteristic zero this is the space
  of symmetric tensors (by polarization), the subspace $\mathrm{Sym}(\mathfrak
  q)\subset\mathrm{Tens}(\mathfrak q)$ of IX.1.5, and the projection
  $\mathrm{Tens}(M)\to\mathrm{Sym}(M)$ maps it isomorphically onto the
  symmetric algebra.
- `cartanEnveloping H` embeds $\mathrm{Sym}(\mathfrak h)$ in
  $U(\mathfrak g)$ by composing $\mathrm{Sym}(\mathfrak h)\to\mathrm{Sym}
  (\mathfrak g)$ with the symmetrization
  `Langlands.Algebra.UniversalEnveloping.symmetricAlgebraSymmetrize`. Since
  $\mathfrak h$ is abelian, it sends $H_1\cdots H_b$ to the product of the
  $H_i$ in $U(\mathfrak g)$; this is the inclusion
  $\mathrm{Sym}(\mathfrak t)=U(\mathfrak t)\subset U(\mathfrak g)$ used in
  the source.

## The map

For a linear map $\sigma$ of $\mathfrak g$, `twistedCommutator σ X` is the
operator $Y\mapsto Y\,\sigma(X)-XY$ of $U(\mathfrak g)$, that is
$R_{\sigma X}-L_X$ in the notation of IX.1.5, with $L_X$ and $R_X$ left and
right multiplication. `twistedCommutatorAlgebra H σ` extends
$X\mapsto R_{\sigma X}-L_X$ from $\mathfrak q$ to an algebra map on
$\mathrm{Tens}(\mathfrak q)$, so that the word $X_1\cdots X_a$ acts by
$(R_{\sigma X_1}-L_{X_1})\circ\cdots\circ(R_{\sigma X_a}-L_{X_a})$.
`harishChandraMap H σ` is
\[
 \Gamma_\sigma:\mathrm{Tens}(\mathfrak q)\otimes_{\mathbb C}
 \mathrm{Sym}(\mathfrak h)\to U(\mathfrak g),\qquad
 X_1\cdots X_a\otimes H\mapsto
 (R_{\sigma X_1}-L_{X_1})\cdots(R_{\sigma X_a}-L_{X_a})H,
\]
which is IX.1.5 (1) with $\sigma=\operatorname{ad}\gamma$, and
`symmetricHarishChandraMap H σ` is its restriction to
$\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)$.

## Regularity and the discriminant

`IsRegularTwist H σ` says that the Lie algebra automorphism $\sigma$ maps
$\mathfrak h$ into itself and that every vector of $\mathfrak g$ fixed by
$\sigma$ lies in $\mathfrak h$. For $\gamma\in\widetilde T_{\widetilde
G\text{-reg}}(\mathbb C)$ and $\sigma=\operatorname{ad}\gamma$ this holds:
$\operatorname{ad}\gamma$ normalizes $\mathfrak t$, and the centralizer of
$\gamma$ in $\mathfrak g$ is $\mathfrak t^\theta\subset\mathfrak t$ by
regularity. The statement uses only this Lie algebra condition, so it covers
every such $\sigma$ and not only those of the form $\operatorname{ad}\gamma$.

`starDiscriminant H σ` is $\det(1-\sigma\mid\mathfrak q)$ when $\sigma$
preserves $\mathfrak q$, and $0$ otherwise. For $\sigma=\operatorname{ad}
\gamma$, the basis $E((\alpha),\gamma,\zeta)$ of $\mathfrak q$ on p. 987
consists of eigenvectors of eigenvalue $\zeta\nu_{(\alpha)}(\gamma)$, so the
determinant is
$\prod_{\alpha\in\Sigma(T)_\theta}\prod_{\zeta\in\zeta_{n_\alpha}}
(1-\zeta\nu_{(\alpha)}(\gamma))=D^{\widetilde G}_\star(\gamma)$. This file
does not state that identification.

## The statement

`HarishChandraMapStatement` states: for every finite-dimensional complex Lie
algebra $\mathfrak g$, split Cartan subalgebra $\mathfrak h$ and regular twist
$\sigma$,

1. $\sigma$ preserves $\mathfrak q$;
2. $\det(1-\sigma\mid\mathfrak q)\neq0$;
3. $\Gamma_\sigma$ restricts to a linear bijection
   $\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to
   U(\mathfrak g)$.

Item 3 is the isomorphism of IX.1.5 after (1). Items 1 and 2 are the facts
that make $D^{\widetilde G}_\star(\gamma)$ a nonzero number on the regular
set, as in the remark on p. 987.

The mathematical reason is as follows. $\sigma$ permutes the nonzero weights,
so it preserves $\mathfrak q$; a vector of $\mathfrak q$ fixed by $\sigma$ lies
in $\mathfrak h\cap\mathfrak q=0$, so $1-\sigma$ is invertible on $\mathfrak
q$. For the PBW filtration, $R_{\sigma X}-L_X$ raises degree by one and acts
on the associated graded algebra $\mathrm{Sym}(\mathfrak g)$ as
multiplication by $\sigma X-X$. Hence the associated graded map of
$\Gamma_\sigma$ on $\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)$
is the isomorphism onto $\mathrm{Sym}(\mathfrak q\oplus\mathfrak h)=
\mathrm{Sym}(\mathfrak g)$ induced by $(\sigma-1)|_{\mathfrak q}\oplus
\mathrm{id}_{\mathfrak h}$, and a filtered map with bijective associated
graded map is bijective. This file states the result and does not prove it.

## Conventions

Mœglin–Waldspurger note (IX.1.5 (4)) that they favour left translations
whereas the cited sources use right translations; the operator
$R_{\sigma X}-L_X$ here is the one written in IX.1.5 (1).
