# One endoscopic contribution to a level expansion: proof

`Langlands.Stabilization.Global.heckeTerm` proves
[`HeckeTermStatement`](HeckeTerm.md), the inner sum (3.3.7) of Arthur, *The
Endoscopic Classification of Representations*, §3.3, pp. 141–143, for one
datum. Throughout, `X` is the ambient stage, `Y` the auxiliary stage, `M` the
matching data with unramified transfer `T = M.T`, and $S$ a finite set of finite
places with `X.V ⊆ S`. The hypotheses are `M.Lifts`, `M.AtLevel S`, closure of
`X.Level S` under the ambient spherical action, and `Y.StableExpansion L P A`.
From `M.AtLevel S` the proof uses `source : Y.V ⊆ S`, `unramified : T.bad ⊆ S`,
the uniform transfer of Hecke bounds `transfer` and the spherical fundamental
lemma `fundamental`. In particular every place outside $S$ lies outside
`T.bad`, hence outside `X.U.bad` (by `T.target`).

## Local lifts and the first conclusion

`HeckeMatching.embedding_matches_unique`. At a place $v\notin$ `T.bad`, two
classes $c,d$ matching the same auxiliary class $c'$ are equal: `T.satake`
writes both `X.U.eval v c` and `X.U.eval v d` as the same finite sum
$\sum_y p(y)\,$`Y.U.eval v c' y` over the Satake pullback, and
`X.U.separates` is injectivity of `X.U.eval v`.

`HeckeMatching.relatedAt_unique`. Consequently, if `T.bad ⊆ S`, a family
`a : X.U.CAAt X.D S` with `M.RelatedAt b a` is unique: its value at every
$v\notin S$ is determined.

`HeckeSpectrum.centralTest` is the basis test at $v\notin S$ given by a central
element $z$ of the local group with the singleton transversal $\{z\}$: since
$z$ is central, $KzK=zK$ and $z^{-1}k_1zk_2=k_1k_2\in K$.
`HeckeSpectrum.centralTest_apply`: if $w\in$ `D.X` has adelic value
`atOnePlace v z`, its convolution action on a test $f$ of `D.space` is
$f(w^{-1}y)=f(y\,w^{-1})=\chi(w)f(y)$, using that $w^{-1}$ is central and the
equivariance $f(xz)=f(x)\chi(z)^{-1}$ in the definition of `HeckeData.space`.

`HeckeStage.eval_central`. Let `ExpandsAt X.V L P` hold, `X.V ⊆ S`, and let
$b$ lie in the support of $P_S(g)$. Apply the eigenrelation `ExpandsAt.eigen`
to the spherical test $[(1,[\,$`centralTest`$\,])]$. Its convolution is
$\chi(w)\,g$, so by linearity the left side is $\chi(w)P_S(g)(b)$, while the
transform is `X.U.eval v (b_v) z`. Cancelling $P_S(g)(b)\neq0$ gives
`X.U.eval v (b_v) z = χ(w)`.

`HeckeMatching.exists_unique_lift` proves the first conclusion. For $b$ in the
support of $P_S(g)$ and $v\notin S$, `HeckeStage.eval_central` (applied to `Y`
with `hE.level` and `source`) is exactly the hypothesis of `M.Lifts` at $v$,
which gives a local class $c_v$ matching $b_v$. These define a family
`a : X.U.Family S`. For compatibility, the witness $\zeta'$ of `b ∈ CAAt`
is a `CentreExtension` of `Y.D`; `T.central` gives a `CentreExtension` $\zeta$ of
`X.D` and, for almost all $v$, a class matching $b_v$ that agrees with $\zeta$.
By `embedding_matches_unique` that class is $c_v$, so $\zeta$ witnesses
`a ∈ X.U.CAAt X.D S`. By construction `M.RelatedAt b a`; the pair
$(b, a)$ with `Filter.Eventually.of_forall` shows `T.Related (classOf b)
(classOf a)`, which is `T.transfer.val (classOf b) = classOf a` by
`T.transfer.property`. Uniqueness is `relatedAt_unique`.

## The linear map on the ambient level

`HeckeMatching.liftVector S b` is `Finsupp.single a 1` if some `a` is related to
`b`, and `0` otherwise. `HeckeMatching.levelMap S` is the linear map
`Finsupp.linearCombination ℂ (liftVector S)`. With `T.bad ⊆ S`:

* `levelMap_apply`: `levelMap S z a = M.levelTerm z a`, since
  `liftVector S b a` is `1` if `RelatedAt b a` and `0` otherwise
  (`liftVector_apply`, using uniqueness).
* `levelMap_support`: the support of `levelMap S z` lies in the union over the
  support of $z$ of the supports of `liftVector S b`.
* `levelMap_mapDomain`: if every $b$ in the support of $z$ has a related $a$
  with `T.transfer.val (classOf b) = classOf a`, then pushing `levelMap S z`
  forward by `classOf` equals pushing $z$ forward by `T.transfer.val ∘ classOf`;
  term by term, `liftVector S b = single a 1` (`liftVector_eq`).

`HeckeMatching.exists_rep`: every `f : X.Level S` has a bound (the last clause of
`HeckeData.space`), so `AtLevel.transfer` gives a matching `g : Y.Level S`.
`levelRep` chooses one. `levelParts_eq`: two tests at level $S$ matching the same
$f$ have the same stable orbital values, so `StableExpansion.stableAt` gives
equal level components. `HeckeMatching.termMap` is
$f\mapsto$ `levelMap S (P S (levelRep f))`. It is linear because the sum
(scalar multiple) of representatives matches the sum (scalar multiple) of the
tests, by linearity of `M.orbital` and `Y.stable`, and `levelParts_eq` applies.
`termMap_eq`: `termMap f = levelMap S (P S g)` for any matching `g` at level
$S$.

## The five properties and uniqueness

`heckeTerm` takes $R$ = `termMap` and checks the fields of `HeckeMatching.Term`.

* `level`: `termMap_eq` and `levelMap_apply`.
* `group` (`termMap_group`): by `levelMap_mapDomain`, whose hypothesis is the
  existence part of `exists_unique_lift`, then `Finsupp.mapDomain_comp` and
  `Expands.group`, the push-forward of `termMap f` is the push-forward along
  `T.transfer.val` of `A (includeLevel (levelRep f))`. Since `levelRep f` and
  the given $g$ both match $f$, they have the same stable orbital values, and
  stability of $A$ replaces the representative by $g$. This is
  `M.classTerm id (A g)`.
* `total`: summing coefficients is unchanged under `Finsupp.mapDomain`
  (`Finsupp.sum_mapDomain_index`), so the total of `termMap f` is the total of
  `A g`, which is `L g` by `Expands.total`.
* `bound`: for an ambient bound $b$, `AtLevel.transfer` gives an auxiliary bound
  $b'$ and, for each $f$ with bound $b$, a matching $g$ with bound $b'$.
  `ExpandsAt.bound` gives a finite set $C$ containing the support of every such
  $P_S(g)$, and `levelMap_support` bounds the support of `termMap f` by the
  union over $C$ of the supports of `liftVector S c`.
* `eigen`, in three steps.
  - `termMap_basis`, one basis test `bt` at $v\notin S$ with
    $u=$ `bt.apply f`. `AtLevel.fundamental` with the representative of $f$
    gives $w$ at level $S$ matching $u$, transversals `reps`, and
    $w=\sum_y p(y)\sum_{x\in \mathrm{reps}(y)} g(x^{-1}\cdot)$ for the pullback
    $p$ = `T.pull v hv bt.g` (`Pulled`). `HeckeSpectrum.pulledTest` presents
    $\sum_y p(y)1_{KyK}$ as a spherical test on `Y`; by
    `convolve_pulledTest` its convolution is the right side above, and by
    `transform_pulledTest` its transform at a family $c$ is
    $\sum_y p(y)\,$`Y.U.eval v (c_v) y`. `HeckeStage.levelParts_pulled` applies
    `ExpandsAt.eigen` to it: $P_S(w)(c)$ is this transform times
    $P_S(g)(c)$. If $c$ is related to $a$, `T.satake` identifies the transform
    with `X.U.eval v (a_v) bt.g = bt.value a`. Writing both `levelTerm`s as sums
    over the union of the two supports (`levelTerm_eq_sum`) gives
    `termMap u a = bt.value a * termMap f a`.
  - `termMap_word`, by induction on a word: the closure hypothesis applied to
    $[(1,[\mathrm{bt}])]$ keeps each partial convolution in `X.Level S`, and the
    eigenvalues multiply.
  - `termMap_eigen`, by induction on the list presenting a spherical test:
    the empty list convolves to $0$; for a cons, the convolution is
    $t_1\cdot(\text{word}) + (\text{rest})$, both terms lie in `X.Level S` (by
    `termMap_word` and closure), and linearity of `termMap` adds the
    eigenvalues, matching the definition of `transform`.

Uniqueness: if $R'$ also satisfies `Term`, its `level` field at the matching
representative `levelRep f` gives `R' f a = levelTerm (P S (levelRep f)) a =
termMap f a` for every $f$ and $a$.
