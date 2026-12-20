# The annihilator descriptions of the intersections in (20)

`descentCorootAnnihilators` proves `DescentCorootAnnihilatorsStatement` from
[DescentCorootData](DescentCorootData.md) for every `DescentCorootData`
`c`. This is the identification, in Waldspurger §6.3 p. 170, of the two
intersections in (20) with the annihilators of the integral images of the
two coroot lattices in the character lattice of the connected fixed centre.

## Notation

Write $q_E:Y_D\to Y_E$, $q_L:Y_D\to Y_L$ and $q_H:Y_{\rm bar}\to Y_H$
for the character maps of the placements `iE`, `iL`, `iH`, and $r:Y_E\to X$
for `restrict E` at the action $s_E$, the integral map onto the character
lattice $X$ of the connected fixed centre. Evaluation $\mathrm{ev}$
(`iE.fixedEvaluation sE`) sends a point $t\in\operatorname{Hom}(X,\mathbf
C^\times)$ to $t\circ r\circ q_E$, and $T_0$ is the identity component of the
placed fixed centre of $E$. As in the statement, $\gamma\in\Gamma$ acts on
cocharacters by the inverse coweight equivalence, written $y\mapsto\gamma y$;
`dualAction` evaluates a point at the coweight equivalence $\gamma^{-1}y$.

## Evaluation

The first two conjuncts, injectivity of $\mathrm{ev}$ and
$\operatorname{im}\mathrm{ev}=T_0$, are the last two conjuncts of
`PlacedFixedCenterStatement iE sE` from
[PlacedFixedCenter](PlacedFixedCenter.md).
`annihilators_of_placedFixedCenter` derives the whole statement from that
proposition, and `annihilators_of_evaluation` from the two conjuncts alone.
Only the equality $\operatorname{im}\mathrm{ev}=T_0$ is used for the two
intersections. The main theorem `descentCorootAnnihilators` applies
`annihilators_of_placedFixedCenter` to `placedFixedCenter iE sE` from
[PlacedFixedCenterProof](PlacedFixedCenterProof.md).

## Lattice facts

- `restrict_coweight_symm`: $r(\gamma y)=r(y)$ for $y\in Y_E$, since the
  rationalization of $y-\gamma y$ is one of the generating action
  differences of `relations`.
- `mem_latticeAnnihilator_image`: a point $t$ kills the image of the integral
  coroot span of a datum $A$ under $r\circ a$ exactly when
  $t(r(a\check\alpha))=1$ for every coroot $\check\alpha$ of $A$. One
  direction is a special case; the other is induction over the span.
- `dualProjection_injective`: pullback of complex points along a surjective
  character map is injective. It applies to $q_L$ and $q_H$ (the fields
  `onto` of the placements).

## The first intersection

`map_latticeAnnihilator_S₁`. For $t$ put $\lambda_t=t\circ r\circ u$ on
$Y_L$. The field `common` gives $\lambda_t\circ q_L=\mathrm{ev}(t)$. The
point $\lambda_t$ lies in the pinned fixed centre of $L$ exactly when
$t$ kills $S_1$:

- by `coroots₁`, the sets $u(\check\alpha_L)$ and $e_1(\check\alpha_A)$
  coincide, so $\lambda_t$ kills the coroots of $L$ exactly when $t$ kills
  the generators $r(e_1\check\alpha_A)$ of $S_1$;
- fixedness under $s_L$ always holds: writing $y=\gamma(\gamma^{-1}y)$,
  the field `actionL` gives $u(y)=\gamma\,u(\gamma^{-1}y)$, and
  `restrict_coweight_symm` gives $r(u(y))=r(u(\gamma^{-1}y))$.

If $t$ kills $S_1$, then $\mathrm{ev}(t)=\lambda_t\circ q_L$ lies in the
placed fixed centre of $L$ and in $\operatorname{im}\mathrm{ev}=T_0$.
Conversely, a point of the placed fixed centre of $L$ in $T_0$ has the form
$\lambda\circ q_L=\mathrm{ev}(t)=\lambda_t\circ q_L$ with $\lambda$ fixed and
central; injectivity of pullback along $q_L$ gives $\lambda=\lambda_t$, so
$t$ kills $S_1$.

## The second intersection

`map_latticeAnnihilator_S₂` follows the same pattern with
$\lambda_t=t\circ r\circ q_E\circ f\circ v$ on $Y_H$. The field `barred`
($v\circ q_H=\mathrm{id}$) gives
$\lambda_t\circ q_H=\mathrm{ev}(t)\circ f$, the image of $\mathrm{ev}(t)$
under `dualProjection f`. The fields `coroots₂` and `actionH` replace
`coroots₁` and `actionL`. Hence the annihilator of $S_2$ is carried onto the
points of $T_0$ whose projection lies in the full placed fixed centre of $H$.
