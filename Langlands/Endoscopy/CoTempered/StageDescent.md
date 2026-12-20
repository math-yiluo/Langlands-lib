# Realizing the stage maps by actual normalized operators

This module states the descent of normalized intertwining operators through
induction in stages in the form used by the proof of Lemma 6.2.1 of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3, pp. 104–105). There the source applies
Kaletha–Mínguez–Shin–White, *Endoscopic classification of representations:
inner forms of unitary groups* (arXiv:1409.3731), Lemma 2.7.2, three times:

- for a permutation $\sigma\in\mathfrak S_t$ of isomorphic GL blocks, the
  paired operator $\langle\tilde u,\tilde\pi_M\rangle R_P(w_u,\tilde\pi_M,\psi_M)$
  descends to the normalized operator of $\mathrm{GL}_{k_1+\dots+k_t}(E)$,
  through the maximal parabolic $P'$ with Levi
  $M'\cong\mathrm{GL}_{k_1+\dots+k_t}(E)\times G_0$;
- for an inner reflection $u_i$, $i\ne t$, the paired operator is
  $\mathrm{Ind}_{P'}^G\bigl(\mathrm{id}_{\pi_{\psi_t}}\otimes
  \langle\tilde u_i,\tilde\pi_{M_0'}\rangle R_{P\cap G_0'}(w_{u_i},\tilde\pi_{M_0'},\psi_{M_0'})\bigr)$,
  through the maximal parabolic $P'$ with Levi $\mathrm{GL}_{k_t}(E)\times G_0'$;
- for the final reflection $u_t$, the paired operator restricted to
  $I_{P'}(\pi_{M'})$ is the paired operator for $P'$.

`StageDescentStatement` treats the inner and final reflections of one stage
$D=O\circ I$: it yields the data `StageMaps D I O` (in `StagePaths`) that the
abstract reduction asks for. The module `PermutationDescent` treats the
permutations with the structures defined here. The hypotheses identify each
abstract operator of a presentation with an actual normalized operator, given
by Weyl integrals, a normalizing factor and an extension. No hypothesis is a
descent identity.

## Staged views

`StageView P σ₁ σ₂` stages an induction `P : Inducing G` through an outer
parabolic $Q=LU$ (`OuterParabolic`) and an isomorphism
$\theta:L\cong H_1\times H_2$ of topological groups. It consists of a source
refinement $P_0=M_0N_0$ of $Q$ (`Refinement`), a line $\pi_z$ of smooth
representations of $M_0$ on one carrier, a linear isomorphism `bridge` from the
sections of `P` to the direct induction of $\pi_0$, and a `ProductLevi`
structure: under $\theta$, normalized induction from $P_0\cap L$ to $L$ of
$\pi_0$ is the tensor product of the inductions of `σ₁` from $P_1\le H_1$ and of
`σ₂` from $P_2\le H_2$. `StageView.view` reads a section of `P` through
`bridge` and `ProductLevi.view` as a function on $G$ with values in that tensor
product. When one factor carries no induction ($P_1=H_1$ or $P_2=H_2$),
`StageView.firstTop` and `StageView.secondTop` identify the induction from
the whole group with the representation space (`smoothInducedTopLinearEquiv`).

`StageView.InnerLine X a` realizes a self-intertwiner `a` of `P` by the
normalized Weyl operator of a representative $w\in L$ along the line $\pi_z$.
Its fields are those of `GenericIntertwining.NormalizedStepStatement` with
target refinement equal to the source refinement: the representative `w` in a
compact subgroup of $L$; a continuous automorphism $e$ of $M_0$; measures
$\mu$ on the ambient and $\nu$ on the inner Weyl quotient with
$\nu$ the pushforward of $\mu$; the ambient operators $R_z$ and the operators
$J_z$ inside $L$, tied to the Weyl integrals by one factor $r$ in
`Refinement.StageLine`; a preconnected region $\Omega$ containing the
convergence point $s$ and $0$, with $r$ nonzero near $s$ off $s$. At zero, `a`
is $R_0$ followed by the extension:
$$
a(f)=\mathrm{bridge}^{-1}\,\mathrm{induce}(\iota(\kappa))\,R_0\,\mathrm{bridge}(f),
$$
where $\kappa$ is an isomorphism from the $e$-conjugate of $\pi_0$ to
$\pi_0$ and $\iota(\kappa)$ its normalized induction inside $L$
(`StageView.insideExtension`).

## Operators on one factor

`InnerLine.SecondFactor Λ b` realizes an operator `b` on the second factor
induction (from $P_2$ to $H_2$ of `σ₂`) along an inner line `Λ` whose
representative corresponds under $\theta$ to $(1,w_2)$. It gives lines
$\sigma_z$ and $\sigma'_z$ of representations of $P_2$ and of a second parabolic
$P_2'$, product structures `product z` and `product' z` on the inner inductions
of $\pi_z$ and of its $e$-conjugate, and linear maps $J_{2,z}$ between the
second factor inductions, with the hypotheses of
`ProductLevi.SecondLine` for the inner operators $J_z$ of `Λ`, the same
measure $\nu$, factor $r$, point $s$ and region $\Omega$: near $s$ the
operators $J_{2,z}$ are $r(z)^{-1}$ times the Weyl integral on $H_2$ for
$w_2$, matched with the Weyl quotient of $L$ by a measure-preserving `κ₂`,
and the coefficients along a common line are meromorphic on $\Omega$ and
continuous at zero. At zero it adds:

- `start`, a linear isomorphism from the second factor induction of
  $\sigma_0$ to that of `σ₂`, with
  `X.product.equiv t = (product 0).equiv ((id ⊗ start⁻¹) t)`;
- `extension`, a linear map from the second factor induction of
  $\sigma'_0$ to that of `σ₂`, by which the extension of `Λ` acts:
  $\iota(\kappa)\circ(\text{product}'\,0).\text{equiv}
  =X.\text{product}.\text{equiv}\circ(\mathrm{id}\otimes\text{extension})$;
- `factor`: $b=\text{extension}\circ J_{2,0}\circ\text{start}^{-1}$.

So `b` is the paired normalized operator on the factor, through the
identification `start`. The equality of the operator inside $L$ with
$\mathrm{id}\otimes J_{2,0}$ is not assumed; it is the conclusion of
`ProductLevi.SecondNormalizedStatement`. The compatibility of the extension
with the product structure is the statement that the extension of
$\pi_M=\pi_{\psi_t}\boxtimes\pi_{M_0'}$ is the identity on the GL factor
tensored with the extension of $\pi_{M_0'}$.

`InnerLine.FirstFactor Λ b` is the mirror image for an operator on the first
factor induction, with representative $(w_1,1)$, lines on $P_1$ and $P_1'$, and
`ProductLevi.FirstLine`.

## The final reflection

`MainDiagram.OuterLine P Q U view e a b` realizes the operator `a` on `P` and
the operator `b` on `Q` for the final reflection. Its hypotheses are those of
`MainDiagram.OuterDescentStatement`: a reflection of an outer parabolic with
closed fine Levi, Haar measure and its pushforwards to the two Weyl quotients,
a family of main-diagram fibers $F_s$ with charts, raw operators convergent on
a punctured neighbourhood of a point, raw regularity, one common normalizer
near zero, and continuity at zero of the normalized coefficients. It adds the
extensions $e_D$, $e_O$ with $e_D\,i'_0=i_0\,e_O$, representation isomorphisms
`bridgeP`, `bridgeQ` identifying `P` and `Q` with the inductions of the fiber at
zero, the identifications `opP`, `opQ` of `a` and `b` with $e_DB_0$ and
$e_OM_0$, injectivity of the inclusion $i_0$, and the values of the
inclusion read through `view`: the identity on `U` tensored with `e`.

## One stage

`StageRealization D I O` concerns presentations $D$ with $t+1$ blocks, $I$ with
$t$ blocks and $O$ with one block, with matching blocks (`keep`, `last`). It
gives a smooth representation `gl` of $\mathrm{GL}$ of the last block and:

- `inner c`: for each class $c$ of the bottom level, a staged view of the top
  induction `D.ind c` with first factor `gl` (no induction) and second factor
  the inducing representation of `I.ind c`, so that the second factor
  induction is the section space of `I.ind c`;
- `reflect c j`: an `InnerLine` for the inner reflection `D.op c (D.refl j)`;
- `factor c j`: a `SecondFactor` of `reflect c j` for the reflection
  `I.op c (I.refl j)` of the inner presentation;
- `outer j`: for each occurrence $j$ of the intermediate packet, an
  `OuterLine` for the final reflections `D.op c (D.refl last)` and
  `O.op x (O.refl 0)`, between the top induction of its class $c$ and the outer
  induction of its intermediate label $x$, read through `(inner c).firstTop`.

`StageDescentStatement` asserts that every `StageRealization D I O` yields
`StageMaps D I O`.

## How the hypotheses give the conclusions

For an inner reflection, `GenericIntertwining.NormalizedStepStatement`
applied to the line of `Λ` gives $R_0=\mathrm{induce}(J_0)$, and
`ProductLevi.SecondNormalizedStatement` gives
$J_0\circ(\text{product}\,0).\text{equiv}=(\text{product}'\,0).\text{equiv}\circ(\mathrm{id}\otimes J_{2,0})$.
Two applications of `ProductLevi.view_induce`, first for $J_0$ and then for
$\iota(\kappa)$ with `compatible`, together with `initial` and `factor`, turn
the view of `a f` into `id ⊗ b` applied to the view of `f`; reading the first
factor through `firstTop` gives `StageMaps.descend`. The views are injective
because `bridge`, `ProductLevi.view` and the identification of the induction
from the whole group are. For the final reflection,
`MainDiagram.OuterDescentStatement` applied to `outer j` gives the
restriction identity of `StageInclusion.last`.

## Source scope

KMSW prove Lemma 2.7.2 for unitary groups and their inner forms. AGIKMS
applies it to its quasi-split classical groups. The statements here assume
only the parabolic data; the group-specific input, including holomorphy of
the normalized operators at zero, enters through the hypotheses.

This file contains the statements only.
