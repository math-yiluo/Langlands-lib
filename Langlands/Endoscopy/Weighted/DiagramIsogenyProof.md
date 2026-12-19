# Proof of the semisimple isogeny of a twisted diagram

`Langlands.Endoscopy.Weighted.diagramIsogeny` proves
[`DiagramIsogenyStatement`](DiagramIsogeny.md), the rational linear algebra
step of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151. The module first proves the conditional form
`diagramIsogeny_of_rootScale`, which derives the statement from
[`DiagramRootScaleStatement`](DiagramRootScale.md), and then applies it to
`diagramRootScale` from `Langlands.Endoscopy.Weighted.DiagramRootScaleProof`.

Notation: $s$ is `diagramTwist θ`, of order dividing $n$; $\pi$, $f$, $e_1$,
$e_2$ are the maps of `DiagramTorusMaps`; for $i$ in the index set of $A$,
$\alpha_i$ and $\alpha_i^\vee$ are the root and coroot of $A$, $\beta_i$ and
$\beta_i^\vee$ those of $B$ at `matchRoot i`, and $k_i$ is
`DiagramRootTable.multiplier i`. The subscript $\mathbb Q$ denotes the base
change $\mathbb Q\otimes_{\mathbb Z}-$ of a lattice or of a map. Three parts of
`DiagramRootScaleStatement` are used: $k_i>0$, the coroot image
$\pi f e_2(\beta_i^\vee)=k_i\,e_1(\alpha_i^\vee)$, and the Cartan relation
$k_j\langle\alpha_i,\alpha_j^\vee\rangle=k_i\langle\beta_i,\beta_j^\vee\rangle$.

## The rational pairing

For a based datum $C$, `pairing_ratMap` computes the rational pairing on
$1\otimes x$ and $1\otimes y$ as the integral pairing $\langle x,y\rangle$.
`pairing_injective` shows that $x\mapsto\langle x,-\rangle$ is injective on
$X_{\mathbb Q}$: an element $z$ in its kernel has a multiple $c\,z=1\otimes x$
with $c$ a nonzero integer (`IsLocalizedModule.surj`); then $\langle x,y\rangle=0$
for all $y\in Y$, so $x=0$ because the integral pairing is perfect, and hence
$z=0$. Since $X$ and $Y$ have equal rank (`Module.finrank_of_isPerfPair`), so do
$X_{\mathbb Q}$ and the dual of $Y_{\mathbb Q}$ (`finrank_XQ`), and
`pairingEquiv` is the resulting isomorphism
$X_{\mathbb Q}\cong\operatorname{Hom}(Y_{\mathbb Q},\mathbb Q)$.

## The comparison on cocharacters

`π_injOn_fixed` shows that $\pi$ is injective on the vectors fixed by $s$.
If $x,x'$ are fixed and $\pi(x)=\pi(x')$, the kernel condition of
`DiagramTorusQuotient` gives $m>0$ and $y$ with $m(x-x')=y-sy$. Applying
$\sum_{l<n}s^l$, the left side becomes $nm(x-x')$ since $x-x'$ is fixed, and
the right side telescopes to $y-s^ny=0$ (`Finset.sum_range_sub'` and
`period`). As $nm\neq0$ and the lattice is torsion free, $x=x'$. Since $f$
lands in the fixed vectors and $f$, $e_2$ are injective, the integral
comparison $\pi f e_2:Y_B\to Y_{D'}$ is injective (`second_injective`).

Because $\mathbb Q$ is flat over $\mathbb Z$ (`flat_rat`, a localization), the
rational maps `firstRat` $=e_{1,\mathbb Q}:Y_{A,\mathbb Q}\to Y_{D',\mathbb Q}$
and `secondRat` $=(\pi f e_2)_{\mathbb Q}:Y_{B,\mathbb Q}\to Y_{D',\mathbb Q}$
are injective. By the coroot image formula (`secondRat_coroot`),

$$
  (\pi f e_2)_{\mathbb Q}(\beta_i^\vee)=k_i\,e_{1,\mathbb Q}(\alpha_i^\vee).
$$

Since the coroots span $Y_{A,\mathbb Q}$ and $Y_{B,\mathbb Q}$
(`DiagramSemisimple`), `matchRoot` is a bijection and $k_i\neq0$, the two
maps have the same image (`range_firstRat`).

## The isogeny

`push` is the composite of $e_{1,\mathbb Q}$, onto its image, with the inverse
of $(\pi f e_2)_{\mathbb Q}$ on the same image, so that
$(\pi f e_2)_{\mathbb Q}\circ\psi_*=e_{1,\mathbb Q}$ (`secondRat_push`).
Applying this to $\psi_*^{-1}(1\otimes y)$ gives the projection identity
(`project`), and comparing images under the injective map
$(\pi f e_2)_{\mathbb Q}$ gives $\psi_*(\alpha_i^\vee)=k_i^{-1}\beta_i^\vee$
(`push_coroot`).

`pull` is the transpose of `push`: the composite of `pairingEquiv` for $B$,
the dual map of `push`, and the inverse of `pairingEquiv` for $A$. Thus
$\langle\psi^*x,y\rangle=\langle x,\psi_*y\rangle$ (`pairing_pull`). For
`pull_root` it suffices, by injectivity of the pairing of $A$ and since the
coroots span $Y_{A,\mathbb Q}$, to evaluate on $\alpha_j^\vee$:

$$
  \langle\psi^*\beta_i,\alpha_j^\vee\rangle
    =k_j^{-1}\langle\beta_i,\beta_j^\vee\rangle
    =k_i^{-1}\langle\alpha_i,\alpha_j^\vee\rangle
$$

by the Cartan relation, so $\psi^*(\beta_i)=k_i^{-1}\alpha_i$.

`isogeny` assembles the `Nonstandard.Isogeny`. Its four line conditions
follow from the general lemma `carriesLines_of`: a linear isomorphism sending
each vector of a family to a nonzero multiple of a matched vector carries the
lines through the first family onto those through the second
(`Submodule.span_singleton_smul_eq`). For roots and coroots the matching is
`matchRoot` or its inverse, which is onto; for simple roots and simple coroots
it is the condition `based` of the root table, that `matchRoot` sends the
simple indices of $A$ onto those of $B$. `isDiagramIsogeny` collects
`project`, `push_coroot` and `pull_root`.

## The finite actions

Let $a$, $b$ be based actions of $\Gamma$ satisfying `DiagramBasedActions`.
`weight_root` and `coweight_coroot` record that an automorphism of a based
datum acts on rational roots and coroots by its index permutation. In
`pull_comm`, both sides of
$a(g)_{\mathbb Q}\circ\psi^*=\psi^*\circ b(g)_{\mathbb Q}$ are compared on the
roots $\beta_{i}$, which span $X_{B,\mathbb Q}$ (`LinearMap.ext_on`): the
conditions `intertwine` and `scale` turn
$k_i^{-1}\alpha_{g i}$ into $\psi^*(\beta_{g i})$. `push_comm` is the same
argument on the coroots of $A$. The common action has components $a$ and $b$,
with the simple-root conditions `first` and `second` of
`DiagramBasedActions`; finiteness of $\Gamma$ is not used.
