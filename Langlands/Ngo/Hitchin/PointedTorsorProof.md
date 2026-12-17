# The pointed parameter scheme as an étale Weyl torsor: proof

`Langlands.Ngo.Hitchin.PointedTorsorProof.pointedTorsor` proves exactly
`Langlands.Ngo.Hitchin.PointedTorsorStatement.{u}` for an arbitrary universe
`u`. The statement records the pullback assertions about the pointed space of
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §5.3.1, printed pp. 93–94: over the open $U$ of parameters
regular semisimple at the mark, the scheme $P$ of lifts of the mark to the
cameral curve is a finite étale torsor for the Weyl group scheme at the mark,
and forgetting the lift is étale.

## Notation

$X$ is smooth over $B$, $\pi:T\to C$ is a morphism over $X$ whose underlying
scheme map is finite and surjective and étale over the open `rs` of $C$, and
$W$ is a group scheme over $X$ acting on $T$ by $\rho$ with $\pi$ invariant.
For a parameter $a$ and a mark $x:A\to X$, write $U$ for `regularAt X rs a x`,
$P$ for `pointedBase X rs a π x` (a scheme over $U$),
$m:U\to C$ for the marked characteristic `markedCharacteristic X rs a x`
(underlying map `regularMark X rs a x ≫ a.left`), and $e$ for the isomorphism
`pointedToralIso X rs a π x` from $P$ to the pullback
$Q=T\times_{C}U$ (`SchemeAction.InvariantPullback.cover π m`).

## The Lean proof

**The marked characteristic lies in `rs`.** A point of $U$ is a point $s$ of
$A$ whose marked point of the curve family maps into `regularOpen X rs a`, the
preimage of `rs` under $a$. This membership is literally the statement that
$m(s)\in\mathrm{rs}$ (`markedCharacteristic_mem`), so the image of $m$ is
contained in `rs` (`range_markedCharacteristic_subset`).

**Finiteness and surjectivity.** By definition $P\to U$ is the second
projection of the pullback of `(cameralCover X π a).hom` along
`regularMark X rs a x`, and `(cameralCover X π a).hom` is the second
projection of the pullback of `π.left` along `a.left`. Mathlib's instances for
second projections of pullbacks give `IsFinite` and `Surjective` for both
projections in turn (the finiteness of the cameral cover is the Library
instance `cameral_finite`).

**Étaleness (`etale_pointedBase`).** Since the image of $m$ lies in `rs`,
Mathlib's `IsOpenImmersion.lift` factors $m$ as
$U\xrightarrow{m'}\mathrm{rs}\hookrightarrow C$. The Library square
`pointed_toral_isPullback` exhibits $P\to U$ as the pullback of `π.left` along
$m$. Mathlib's square `isPullback_morphismRestrict` exhibits `π.left ∣_ rs`
as the pullback of `π.left` along the inclusion of `rs`. Cancelling this
right-hand square with Mathlib's `IsPullback.of_right'` shows that $P\to U$ is
the pullback of `π.left ∣_ rs` along $m'$. Étale morphisms are stable under
base change (`MorphismProperty.of_isPullback`).

**The torsor property (`isIso_leftSMul_pointed`).** Mathlib's
`ModObj.isIso_leftSMul_iff` reduces invertibility of the shear map
$(g,z)\mapsto(g\cdot z,z)$ to the following: for every scheme $Z$ over $U$ and
all $z,z':Z\to P$ there is a unique $g:Z\to$ `markedWeyl X rs a x W` with
$g\cdot z=z'$.

- `pointedAction_smul` computes the action `pointedAction`, which is
  transported from the action `invariantPullback` on $Q$ through
  `ModObj.ofIso`: $g\cdot z = e^{-1}\circ\bigl(g\cdot(e\circ z)\bigr)$.
  Hence $g\cdot z=z'$ if and only if $g$ moves $e\circ z$ to $e\circ z'$ in
  $Q$ (Mathlib's `Iso.comp_inv_eq`).
- `simplyTransitive_cover` proves unique existence in $Q$. A point $y$ of $Q$
  over $Z$ is determined by its component in $T$, `project π m y`, regarded
  over $X$ (Library `project_injective`). By the Library theorem
  `invariantPullback_act`, the action on $Q$ becomes the action $\rho$ on
  these components after the adjunction bijection
  `baseChangePointsEquiv` between points of the base-changed group over $Z$
  and points of $W$ over $Z$ viewed over $X$. For the two components $t,t'$
  of $y,y'$, `project_comp_left` gives $\pi\circ t = m\circ(Z\to U)=\pi\circ t'$.
  The image of this map lies in the image of $m$, hence in `rs`. The
  hypothesis `SimplyTransitiveOver X rs π ρ`, applied to the test scheme $Z$
  over $X$, gives a unique point $w$ of $W$ with $\rho(w,t)=t'$. Transporting
  uniqueness through the bijection `baseChangePointsEquiv`
  (`Equiv.existsUnique_congr`) gives the unique group element on $Q$.

**Forgetting the lift.** `forgetToRegular X rs a π x` is $P\to U$ followed
by the open immersion `A.left.homOfLE` of $U$ into `genericallyRegular X rs a`.
It is étale as a composite of an étale morphism and an open immersion, and its
composite with the inclusion of `genericallyRegular X rs a` is
`forgetLift X rs a π x` by Mathlib's `Scheme.homOfLE_ι`. The map `forgetLift`
is $P\to U$ followed by the open immersion of $U$ into $A$, hence étale. Since
$P\to U$ is surjective, Mathlib's `range_eq_range_of_surjective` identifies
the image of `forgetLift` with the image of the inclusion of $U$, which is $U$
(`Scheme.Opens.range_ι`).

## Hypotheses not used

The proof uses neither `IsFinite W.X.hom` nor `Etale W.X.hom`: the torsor
property of $P$ comes from `SimplyTransitiveOver` alone, and finiteness and
étaleness of $P$ come from those of $\pi$. Smoothness of $X$ over $B$ enters
only through the definition of `genericallyRegular X rs a`, whose openness
uses that the projection of the curve family is an open map.
