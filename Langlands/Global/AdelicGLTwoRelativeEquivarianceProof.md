# Weyl reflection and exchanged Borel models for $\mathrm{GL}_2/\mathbb Q$

`Langlands.Global.glTwoRelativeEquivariance` proves
`GLTwoRelativeEquivarianceStatement`. See [the statement](AdelicGLTwoRelativeEquivariance.md)
for the three predicates and their relation with Arthur §7 and Mœglin–Waldspurger X.5.1.
Pairs of Borels exist by `glTwoBorels`. For a pair `b`, the three predicates are proved by
`GLTwoRelativeProof.isReflection`, `GLTwoRelativeProof.hasReflectionIndex` and
`GLTwoRelativeProof.transport`.

Write $w$ for `GLTwo.w`, $e$ for the adelic point `GLTwoTransfer.exchange`, $c$ for
`reflection b`, $K$ for the compact subgroup `b.D.K` and $\tau$ for the adjoint action
$g\mapsto ege^{-1}$. `exchange_eq` identifies $e$ with the adelic image of $w$.
`exchange_mem` shows $e\in K$: the standard compact subgroup contains every permutation
matrix (`permutation_mem_standardCompact`). Hence $\tau$ maps $K$ onto itself (`map_K_eq`).

## The self-conjugation and its sign

`isWeylConjugation_reflection`: the ordinary exchange satisfies
$l\circ p\circ \mathrm{Ad}(w) = \mathrm{levi}\circ l\circ p$ (`b.ordinary.embedding`,
`b.ordinary.onLevi`, `b.compatible.levi`). Cancelling the isomorphism
$\mathrm{Ad}(w)$ gives the diagram of `IsWeylConjugation` for $(w,c)$ with
$c=\mathrm{levi}^{-1}$.

*Dimension one.* Pullback of real character parameters along an isomorphism of
parabolics $e'\colon P'\cong P$ is the linear equivalence
[`realParameterRestrictIsoEquiv`](LocalWavePacketParabolicIsoTransport.md).
`relative_map_eq` shows that it maps the relative space of $p$ onto that of
$e'\circ p$, giving the equivalence `relEquiv`.
`X_p_eq` writes `b.X.p` as the parabolic of the standard family of $\mathrm{GL}_2$ at the
block index of `GLTwo.blocks`, composed with `b.upper` and `parabolicIso`. The coroot chart
`relativeSpectralCorootChart` of that family has the relative simple roots as coordinates.
There is exactly one such root (`relativeSimpleRootsEquivFinOne`). Transporting the chart
gives a linear equivalence $\mathbb R^1\cong(\mathfrak a_M^G)^*$ (`exists_lineChart`) and
`finrank_relative`.

*The sign $-1$.* On this line, `selfWeyl_sign` shows that the real parameter map of a
self-conjugation acts by $+1$ or by $-1$. Suppose it acts by $+1$. Then
`weylParameter_eq_of_line_eq` makes the Weyl parameter of $c$ equal to that of the
identity. `exists_levi_of_weylParameter_eq` then writes $w$ as a rational point of the
diagonal Levi (`b.diagonal`). That is impossible (`w_not_mem_levi`): membership in the
block Levi (`mem_blockLevi`) forces the $(1,0)$ entry to vanish, while this entry of the
swap permutation matrix is $1$, and $1\neq0$ in $\mathbb Q$. Hence the action is $-1$
(`reflection_neg`), which completes `IsReflection b`.

## The index set

Let `S` be relative spectral data for the family with the single member `b.X`. Its chart
`S.er` gives `S.m () = 1` by `finrank_relative`. `exists_signIndex` applies to the
self-conjugations of `S`, which are exhaustive and irredundant, using $c\neq\mathrm{id}$
on parameters (`reflection_ne_one`). It gives a bijection
$\mathrm{Bool}\cong T$ under which the real parameter map is the identity at one index
and $x\mapsto -x$ at the other. Since the chart is injective, the coordinate maps `S.τ`
are these two maps (`index_aux`).

## Transport of the imaginary actions

By `glTwoTransfer`, the inner automorphism by $w$ induces $\tau$ on adelic points (`hadj`).
For realized right actions `B` of `b.X` and `C` of `b.Y`, it also gives a family of unitary
operators $T_a\colon H_X\to H_Y$ such that:

- $T_a$ sends a section $v$ of $h$ to the section $g\mapsto v(e^{-1}ga)$ of $T_ah$;
- $T_a = C(ae^{-1})\,T_e$.

Put $L=T_1$. Its section property is the required one.

*Compact elements.* For $k\in K$, every imaginary action satisfies $I(\mu,k)=C(k)$
(`compact_action`). On a form both sides are represented by $g\mapsto v(gk)$, since
the height ratio is trivial on $K$ (`parameterRightAction_compact`). `ext_on_forms` then
extends the equality to the whole space.

*The conjugated operator.* Put $\mu=w\nu$. `exchange_intertwine` proves
$T_e\,I_X(\nu,y)=I_Y(\mu,eye^{-1})\,T_e$. By `ext_on_forms` it suffices to test on a form
$v$ representing $h$. Three facts are needed:

- `transported_form`: $v(e^{-1}\cdot e)$ is a form for `b.Y`. This is `TransferSquare.form`
  for the transport square built from `b.ordinary` and `b.compatible`, together with
  $\tau(K)=K$.
- `param_section`: the imaginary translate of a section is again a section.
- `heightPower_exchange`: $p^Y_{i\mu}(ege^{-1})=p^X_{i\nu}(g)$. Decompose $g=qk$ with
  $k\in K$. Then $ege^{-1}$ is the image of $q$ in the lower Borel times
  $eke^{-1}\in K$. The pullback of $\mu$ along the parabolic isomorphism of the exchange is
  $\nu$ (`pullback_realWeyl`, by `b.ordinary.projection` and `realWeylParameter_id`).
  Restricting the imaginary parameter commutes with this pullback (`restrict_imaginary`).

Both sides are then represented by
$g\mapsto v(e^{-1}gey)\,p^X_{i\nu}(e^{-1}gey)/p^X_{i\nu}(e^{-1}ge)$.

*Conclusion.* `transport` combines these facts. By $T_1=C(e^{-1})T_e$ and
$C(e^{-1})=I_Y(\mu,e^{-1})$:

$$
 L\,I_X(\nu,y)=I_Y(\mu,e^{-1})\,I_Y(\mu,eye^{-1})\,T_e
 =I_Y(\mu,ye^{-1})\,T_e=I_Y(\mu,y)\,I_Y(\mu,e^{-1})\,T_e=I_Y(\mu,y)\,L .
$$

At the origin, `imaginaryInducedAction` identifies $I_X(0,\cdot)$ and $I_Y(0,\cdot)$ with
right actions. `IsStandardAtZero.intertwine` then gives $I\,I_Y(0,y)=I_X(0,y)\,I$
(`standard_intertwine`).
