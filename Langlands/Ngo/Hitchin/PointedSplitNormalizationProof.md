# Pulling the equivariant normalization to the pointed split family

`Langlands.Ngo.Hitchin.pointedSplitNormalization` proves
[`PointedSplitNormalizationStatement`](PointedSplitNormalization.md).
The construction occurs in Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §5.2 on p. 92, the
cartesian diagram before (5.3.3) on p. 94, §5.4.2 and the proof of
Proposition 5.4.3 on pp. 95–96 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Ngô uses the family over the pointed normalization space to study the
connected components of the normalized split curve. The theorem constructs
the family and its action for **any** relative equivariant normalization
over the generically regular open. It does not require universality or a
choice of a point of the splitting cover.

## The comparison of curves

Write $S$ for `regularBase`, $S'$ for `pointedSpace` and $t:S'\to S$ for
`forgetToRegular`. Its composite with the open immersion into the original
parameter space $A$ is `forgetLift`. Functoriality of pullback therefore
identifies the pointed parameter with the pullback of the regular one.
The map $t$ is étale by `PointedTorsorProof.etale_pointedBase` followed by
an open immersion. Both parameter schemes are Noetherian. Indeed, $A$ is
of finite type over the field, $S$ is open in $A$, and $S'$ is finite over
the open regular at the mark by `pointed_toral_isPullback`.

Let $Y$ and $Y'$ be the cameral covers over $S$ and $S'$. The two pullback
squares over the toral map give a comparison $d:Y'\to Y$ preserving the
toral coordinate. Pasting with `family_isPullback` gives
$Y'\simeq Y\times_S S'$ in `cameralSquare`. In particular $d$ is étale.
The projection $e:V=Y'\times_X P\to Y'$ of the split cameral cover is
finite, étale and surjective by base change from $P\to X$. The composite
$h=d\circ e$ is étale and has the two coordinates in `IsPointedSplitProjection`.

Generic regularity on $S$ follows from `genericallyRegular_regularParameter`
and passes to $S'$ by `genericallyRegular_pullback`. Thus
`cameralCover_isGenericallyEtaleCurveCover` applies to both families.
`IsGenericallyEtaleCurveCover.of_finite_etale` gives the same property for
$V$ over the relative curve. The theorem `reducedCurveFamily` for these covers
gives the projective flat families with reduced one-dimensional fibres used
below, over $N$ for $Y$ and over $N'=N\times_S S'$ for $V$.

## The cartesian source

For the given $M$ write $Z$ for its source and $\xi:Z\to Y\times_S N$
for its normalization map. The proof `changeParameter` identifies

$$
Y'\times_{S'} N' \simeq (Y\times_S N)\times_N N'.
$$

Pullback pasting and cancellation give this identification and show that
the map to $Y\times_S N$ is also the pullback of $d$. The base change
clause of `simultaneousNormalizationFibers` pulls $\xi$ back along
$N'\to N$. `IsSimultaneousNormalization.of_finite_etale` transports the
result along the displayed isomorphism. Pasting the resulting squares
identifies the new source with $Y'\times_Y Z$ and gives its projection to $N$.

Next `changeAndSplit` applies `NormalizationFamily.etaleLift` along $e$.
Pasting once more gives the cartesian square with source $V\times_Y Z$
over $h$. Its map to $Z$ followed by $Z\to N$ equals its projection to
$N'$ followed by $N'\to N$.

## The action on the source

For $g=(w,b)\in W\rtimes_\varphi D$ let $\sigma_g$ act on $V$ by
`splitCameralAction`. At a test point $v$ with frame $r$, the deck move
first gives $br$. The group scheme element acting on the cameral coordinate
is $c_g(v)=F.\mathrm{coord}(w)(br)$. In `deckCoordinates` the change of
frame identity `F.change` yields

$$
c_1(v)=1,\qquad c_{gg'}(v)=c_g(\sigma_{g'}v)c_{g'}(v).
$$

`transportCoordinates` regards these elements as points of the group
scheme over the original curve family via `baseChangePointsEquiv`. This
multiplicative equivalence is natural under precomposition, so it preserves
both identities. The projection of the cameral action to the toral scheme
is the original action by `invariantPullback_act`. The toral coordinate of
$h$ then gives $h(\sigma_g v)=c_g(v)\cdot h(v)$, since projection to the
toral scheme determines a cameral point over a fixed curve point.

Consequently `liftAction` can send $(v,z)$ in the cartesian source to
$(\sigma_g v,c_g(v)\cdot z)$ using the relative action of $M$. Equivariance
of $M$ gives the pullback compatibility. The two identities above and
naturality give the group law on the two projections. In `equivariantLift`
the action fixes the $N$ coordinate by `M.invariant` and the $S'$ coordinate
because $\sigma_g$ acts over $S'$. These projections determine the map to
$N'$. Thus `actionOver` gives an action over $N'$, and the projection to
$V$ intertwines it with `splitParameterAction` as required.
